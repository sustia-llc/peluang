//! The rejections of `decision::ValueTable::new`, `decision::hurwicz`,
//! `credal::CredalSet::table`, `credal::CredalSet::lower` and
//! `credal::CredalSet::upper`, on `Exact` weights in every feature lane, each
//! with its fields: `ValueTable::new` returns `Error::TooLarge` and
//! `Error::EmptyTable` on inputs that also fail its length test, and
//! `Error::DataLength`; `hurwicz` returns `Error::OptimismOutOfRange` below 0
//! and above 1, and scores at 0 and at 1; `CredalSet::table`, `lower` and
//! `upper` return `Error::ValueLength`.

use peluang::credal::CredalSet;
use peluang::decision::{ValueTable, hurwicz};
use peluang::error::{Error, Result};
use peluang::finset::FinObj;
use peluang::kernel::Kernel;
use peluang::prob::Exact;

fn r(n: i64, d: i64) -> Exact {
    Exact::new(n.into(), d.into())
}

/// `count` values, each 1.
fn ones(count: usize) -> Vec<Exact> {
    vec![r(1, 1); count]
}

#[test]
fn value_table_new_returns_too_large_ahead_of_data_length() {
    let got = ValueTable::new(usize::MAX, 2, ones(5));
    assert!(
        matches!(
            got,
            Err(Error::TooLarge {
                fst: usize::MAX,
                snd: 2,
                source: None
            })
        ),
        "ValueTable::new(usize::MAX, 2, 5 values): expected TooLarge {{ fst: usize::MAX, snd: 2, \
         source: None }} ahead of DataLength, observed {got:?}"
    );
}

#[test]
fn value_table_new_returns_empty_table_ahead_of_data_length() {
    for (scenarios, alternatives) in [(0, 3), (3, 0), (0, 0)] {
        let got = ValueTable::new(scenarios, alternatives, ones(1));
        assert!(
            matches!(got, Err(Error::EmptyTable { scenarios: s, alternatives: a })
                if s == scenarios && a == alternatives),
            "ValueTable::new({scenarios}, {alternatives}, 1 value): expected EmptyTable {{ \
             scenarios: {scenarios}, alternatives: {alternatives} }} ahead of DataLength, \
             observed {got:?}"
        );
    }
}

#[test]
fn value_table_new_returns_data_length() {
    for found in [5, 7] {
        let got = ValueTable::new(2, 3, ones(found));
        assert!(
            matches!(got, Err(Error::DataLength { expected: 6, found: f }) if f == found),
            "ValueTable::new(2, 3, {found} values): expected DataLength {{ expected: 6, found: \
             {found} }}, observed {got:?}"
        );
    }
}

#[test]
fn hurwicz_returns_optimism_out_of_range() -> Result<()> {
    let table = ValueTable::new(2, 2, vec![r(0, 1), r(3, 1), r(2, 1), r(1, 1)])?;
    for optimism in [r(-1, 4), r(3, 2)] {
        let got = hurwicz(&table, &optimism);
        assert!(
            matches!(&got, Err(Error::OptimismOutOfRange { optimism: o }) if *o == optimism),
            "hurwicz(table, {optimism}): expected OptimismOutOfRange {{ optimism: {optimism} }}, \
             observed {got:?}"
        );
    }
    for (optimism, expected) in [(r(0, 1), [r(0, 1), r(1, 1)]), (r(1, 1), [r(2, 1), r(3, 1)])] {
        let got = hurwicz(&table, &optimism);
        assert!(
            got.as_ref().is_ok_and(|scores| *scores == expected),
            "hurwicz(table, {optimism}), an end of [0, 1]: expected Ok({expected:?}), observed \
             {got:?}"
        );
    }
    Ok(())
}

/// The credal set of the states `(1/4, 3/4)` and `(1, 0)` of `[2]`.
fn set() -> Result<CredalSet> {
    let two = FinObj::new(2);
    CredalSet::new(
        &two,
        &[
            Kernel::state(two.clone(), vec![r(1, 4), r(3, 4)])?,
            Kernel::state(two.clone(), vec![r(1, 1), r(0, 1)])?,
        ],
    )
}

#[test]
fn credal_table_returns_value_length() -> Result<()> {
    let set = set()?;
    for scenarios in [1, 3] {
        let got = set.table(&ValueTable::new(scenarios, 2, ones(scenarios * 2))?);
        assert!(
            matches!(got, Err(Error::ValueLength { expected: 2, found: f }) if f == scenarios),
            "CredalSet::table on a table of {scenarios} scenarios, over an object of 2 outputs: \
             expected ValueLength {{ expected: 2, found: {scenarios} }}, observed {got:?}"
        );
    }
    Ok(())
}

#[test]
fn lower_and_upper_return_value_length() -> Result<()> {
    let set = set()?;
    for found in [1, 3] {
        for (name, got) in [
            ("lower", set.lower(&ones(found))),
            ("upper", set.upper(&ones(found))),
        ] {
            assert!(
                matches!(got, Err(Error::ValueLength { expected: 2, found: f }) if f == found),
                "CredalSet::{name} on {found} values, over an object of 2 outputs: expected \
                 ValueLength {{ expected: 2, found: {found} }}, observed {got:?}"
            );
        }
    }
    Ok(())
}

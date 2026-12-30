//! The errors of `Gaussian::read`, with the state after each one, and the text
//! of the variants `NoSuchCoordinate`, `NotSymmetric`,
//! `NotPositiveSemidefinite` and `ZeroVariance` of `Error`.

use peluang::error::Error;
use peluang::gaussian::Gaussian;

use crate::gaussian_fixtures::{ints, q};

#[test]
fn read_rejects_an_unknown_coordinate_and_keeps_the_state() -> anyhow::Result<()> {
    let mut gaussian = Gaussian::new(ints(&[5, 7]), ints(&[2, 1, 1, 2]))?;
    let before = gaussian.clone();
    for index in [2, 3, usize::MAX] {
        let got = gaussian.read(index, &q(6, 1));
        assert!(
            matches!(got, Err(Error::NoSuchCoordinate { coordinate, coordinates: 2 })
                if coordinate == index),
            "the coordinate {index}: expected NoSuchCoordinate {{ coordinate: {index}, \
             coordinates: 2 }}, observed {got:?}"
        );
        assert_eq!(gaussian, before, "the state after the coordinate {index}");
    }
    let mut empty = Gaussian::new(Vec::new(), Vec::new())?;
    let got = empty.read(0, &q(6, 1));
    assert!(
        matches!(
            got,
            Err(Error::NoSuchCoordinate {
                coordinate: 0,
                coordinates: 0
            })
        ),
        "an empty model: expected NoSuchCoordinate {{ coordinate: 0, coordinates: 0 }}, observed \
         {got:?}"
    );
    Ok(())
}

#[test]
fn read_rejects_a_variance_of_zero_and_keeps_the_state() -> anyhow::Result<()> {
    let mut gaussian = Gaussian::new(ints(&[5, 7]), ints(&[2, 1, 1, 2]))?;
    gaussian.read(0, &q(6, 1))?;
    let before = gaussian.clone();
    for value in [q(6, 1), q(9, 1), q(0, 1)] {
        let got = gaussian.read(0, &value);
        assert!(
            matches!(got, Err(Error::ZeroVariance { coordinate: 0 })),
            "a second reading of the coordinate 0, at {value}: expected ZeroVariance {{ \
             coordinate: 0 }}, observed {got:?}"
        );
        assert_eq!(gaussian, before, "the state after the value {value}");
    }

    let mut gaussian = Gaussian::new(ints(&[5, 7]), ints(&[2, 0, 0, 0]))?;
    let before = gaussian.clone();
    let got = gaussian.read(1, &q(9, 1));
    assert!(
        matches!(got, Err(Error::ZeroVariance { coordinate: 1 })),
        "a reading of the coordinate 1, whose variance is 0: expected ZeroVariance {{ \
         coordinate: 1 }}, observed {got:?}"
    );
    assert_eq!(gaussian, before, "the state after the coordinate 1");
    Ok(())
}

#[test]
fn each_error_has_its_text() {
    let cases = [
        (
            Error::NoSuchCoordinate {
                coordinate: 5,
                coordinates: 2,
            },
            "coordinate 5 is not below the count 2 of coordinates",
        ),
        (
            Error::NotSymmetric { row: 1, column: 2 },
            "covariance is not symmetric at row 1, column 2",
        ),
        (
            Error::NotPositiveSemidefinite { coordinate: 3 },
            "covariance is not positive semidefinite, found at coordinate 3",
        ),
        (
            Error::ZeroVariance { coordinate: 4 },
            "the variance of coordinate 4 is 0",
        ),
    ];
    for (error, text) in cases {
        assert_eq!(error.to_string(), text, "{error:?}");
    }
}

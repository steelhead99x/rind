// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;

#[test]
fn params() {
    let single_lane = Config {
        memory_kib: 8,
        passes: 1,
        lanes: 1,
    };
    let three_lanes = Config {
        memory_kib: 8 * 3,
        lanes: 3,
        ..single_lane
    };
    let max_lanes = Config {
        memory_kib: u32::MAX,
        lanes: (1 << 24) - 1,
        ..single_lane
    };
    assert_eq!(
        Params::new(single_lane),
        Ok(Params {
            memory_kib: 8,
            passes: 1,
            lanes: 1,
        })
    );
    assert_eq!(Params::new(three_lanes).map(|p| p.lanes), Ok(3));
    assert_eq!(Params::new(max_lanes).map(|p| p.lanes), Ok((1 << 24) - 1));

    for invalid in [
        Config {
            memory_kib: 7,
            ..single_lane
        },
        Config {
            passes: 0,
            ..single_lane
        },
        Config {
            lanes: 0,
            ..single_lane
        },
        Config {
            memory_kib: 8 * 3 - 1,
            ..three_lanes
        },
        Config {
            lanes: 1 << 24,
            ..max_lanes
        },
    ] {
        assert_eq!(Params::new(invalid), Err(Error::Unsupported));
    }
    for recommended in [Params::FIRST_RECOMMENDED, Params::SECOND_RECOMMENDED] {
        let Params {
            memory_kib,
            passes,
            lanes,
        } = recommended;
        assert_eq!(
            Params::new(Config {
                memory_kib,
                passes,
                lanes
            }),
            Ok(recommended)
        );
    }
}

#[cfg(target_pointer_width = "64")]
#[test]
fn tag_length_must_fit_rfc9106() {
    let secret = Secret::new(b"password");
    let max = u32::MAX as usize;
    assert_eq!(secret.check_lengths(b"saltsalt", max), Ok(()));
    assert_eq!(
        secret.check_lengths(b"saltsalt", max + 1),
        Err(Error::WrongLength)
    );
}

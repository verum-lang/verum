//! Two comparison values and one wrong retained bit, at the last
//! compatible owner. Both production replay and the independent transfer
//! start from the same uncompressed event.
use super::fixture::owners;
use verum_gst_reduction::Event;

pub(super) fn missing_last(count: u64) -> Event {
    assert!(count >= 2 && count % 2 == 0);
    let mut event = owners(count);
    for row in event.candidates.iter_mut().step_by(2) {
        row.output[0] = 8;
    }
    event.retained.retain(|id| id % 2 == 1 && *id != count - 1);
    event
}

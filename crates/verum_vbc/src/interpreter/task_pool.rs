//! Each interpreter owns its pool handles, completed results, and detached
//! global callbacks. A detached callback can retain its activation at a yield.

use super::{InterpreterError, InterpreterResult, state::TaskId};
use verum_common::{Map, Set};

#[derive(Default)]
pub(super) struct TaskPools {
    next_handle: i64,
    owners: Set<i64>,
    completed: Map<i64, i64>,
    dispatched: Set<TaskId>,
    dispatch_error: Option<InterpreterError>,
}

impl TaskPools {
    fn next(&mut self) -> InterpreterResult<i64> {
        self.next_handle =
            self.next_handle
                .checked_add(1)
                .ok_or_else(|| InterpreterError::Panic {
                    message: "blocking worker handle space exhausted".into(),
                })?;
        Ok(self.next_handle)
    }

    pub(super) fn create(&mut self) -> InterpreterResult<i64> {
        let handle = self.next()?;
        self.owners.insert(handle);
        Ok(handle)
    }

    pub(super) fn require(&self, handle: i64) -> InterpreterResult<()> {
        if self.owners.contains(&handle) {
            Ok(())
        } else {
            Err(InterpreterError::Panic {
                message: "blocking pool is closed or unknown".into(),
            })
        }
    }

    pub(super) fn destroy(&mut self, handle: i64) -> InterpreterResult<()> {
        self.require(handle)?;
        self.owners.remove(&handle);
        Ok(())
    }

    pub(super) fn complete(&mut self, result: i64) -> InterpreterResult<i64> {
        let handle = self.next()?;
        self.completed.insert(handle, result);
        Ok(handle)
    }

    pub(super) fn take(&mut self, handle: i64) -> InterpreterResult<i64> {
        self.completed
            .remove(&handle)
            .ok_or_else(|| InterpreterError::Panic {
                message: "blocking task is unknown or already collected".into(),
            })
    }

    pub(super) fn dispatch(&mut self, task: TaskId) {
        self.dispatched.insert(task);
    }

    pub(super) fn finish_dispatch(&mut self, task: TaskId) -> bool {
        self.dispatched.remove(&task)
    }

    pub(super) fn has_dispatched(&self) -> bool {
        !self.dispatched.is_empty()
    }

    pub(super) fn report_dispatch_error(&mut self, error: InterpreterError) {
        self.dispatch_error.get_or_insert(error);
    }

    pub(super) fn has_dispatch_error(&self) -> bool {
        self.dispatch_error.is_some()
    }

    pub(super) fn check_dispatch(&mut self) -> InterpreterResult<()> {
        match self.dispatch_error.take() {
            Some(error) => Err(error),
            None => Ok(()),
        }
    }

    pub(super) fn clear(&mut self) {
        self.owners.clear();
        self.completed.clear();
        self.dispatched.clear();
        self.dispatch_error = None;
    }
}

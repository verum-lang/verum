use crate::TypeError;
use verum_common::List;
use verum_diagnostics::Diagnostic;

/// Sparse positions in the checker's diagnostic stream. A directly emitted
/// warning has no TypeError and can occur before, after or between errors.
#[derive(Default)]
pub(super) struct DiagnosticSources {
    positions: List<usize>,
    errors: List<TypeError>,
}

impl DiagnosticSources {
    pub(super) fn errors(&self) -> &List<TypeError> {
        &self.errors
    }

    #[cfg(test)]
    pub(super) fn into_errors(self) -> List<TypeError> {
        self.errors
    }

    pub(super) fn push(&mut self, diagnostics: &mut List<Diagnostic>, error: TypeError) {
        self.positions.push(diagnostics.len());
        diagnostics.push(error.to_diagnostic());
        self.errors.push(error);
    }

    pub(super) fn truncate(&mut self, count: usize) {
        self.positions.truncate(count);
        self.errors.truncate(count);
    }

    pub(super) fn render(
        &self,
        diagnostics: &[Diagnostic],
        mut render: impl FnMut(&TypeError) -> Diagnostic,
    ) -> impl Iterator<Item = Diagnostic> {
        let mut sources = self.positions.iter().zip(self.errors.iter()).peekable();
        diagnostics.iter().enumerate().map(move |(index, diagnostic)| {
            match sources.next_if(|(position, _)| **position == index) {
                Some((_, error)) => render(error),
                None => diagnostic.clone(),
            }
        })
    }
}

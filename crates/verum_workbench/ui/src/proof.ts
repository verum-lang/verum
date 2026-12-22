import { m, type Localized } from './i18n.ts';
import { parseArguments, type Receipt } from './model.ts';
import { sourceByteRange, sourceHash } from './source.ts';

/** The host validates the report; navigation also checks the exact visible text.
 * Callers must recheck the document revision after this asynchronous operation. */
export async function proofSourceRange(receipt: Receipt, span: unknown, path: string, hash: string | null, source: string) {
  const report = parseArguments(receipt.proof), binding = parseArguments(report.source), location = parseArguments(span);
  const outcomes: Record<string, Receipt['status']> = { verified: 'succeeded', rejected: 'failed', unsupported: 'unsupported' };
  if (receipt.saved_requires) return null;
  if (receipt.check_requires) {
    outcomes.inconclusive = 'inconclusive';
    outcomes.unavailable = 'inconclusive';
  }
  if (receipt.check_requires && report.status === 'verified') {
    const diagnostic = preconditionMessage(receipt);
    if (!diagnostic) return null;
    outcomes.verified = receipt.status;
  }
  if (receipt.kind !== 'proof' || typeof report.status !== 'string' || !Object.hasOwn(outcomes, report.status)
    || receipt.status !== outcomes[String(report.status)]
    || path !== receipt.path || hash !== receipt.source_hash || binding.sha256 !== hash
    || !receipt.declaration || binding.declaration !== receipt.declaration
    || !receipt.proof_profile || !['verum-source-pi-id/1', 'verum-source-finite/1'].includes(receipt.proof_profile) || report.profile !== receipt.proof_profile
    || typeof location.sha256 !== 'string') return null;
  const decoded = sourceByteRange(source, location.start, location.end);
  if (!decoded) return null;
  const [actualSource, actualSpan] = await Promise.all([sourceHash(source), sourceHash(decoded.text)]);
  return actualSource === hash && actualSpan === location.sha256 ? decoded.range : null;
}

function inputLabel(argument: unknown): string | null {
  const constructor = parseArguments(parseArguments(argument).Construct);
  const name = parseArguments(parseArguments(constructor.data).Data).name;
  const index = constructor.constructor;
  if (typeof name !== 'string' || typeof index !== 'number' || !Number.isSafeInteger(index) || index < 0) return null;
  if (name === 'verum-source-finite/1:Bool') return index === 0 ? 'false' : index === 1 ? 'true' : null;
  // The kernel transports constructor indices, not source variant names.
  return name.startsWith('source:') ? name.split(':').at(-1) + '[' + index + ']' : null;
}

/** Only display a completed, host-validated result for this exact operation. */
export function preconditionMessage(receipt: Receipt): Localized | null {
  const report = parseArguments(receipt.proof), source = parseArguments(report.source);
  if (receipt.saved_requires) return m('Saved result. Check again to verify admissible inputs.');
  if (receipt.kind !== 'proof' || receipt.proof_profile !== 'verum-source-finite/1'
    || report.profile !== receipt.proof_profile || receipt.exit_code !== 0 || report.status !== 'verified'
    || !receipt.declaration || source.declaration !== receipt.declaration || source.sha256 !== receipt.source_hash) return null;
  const implementation = parseArguments(report.implementation);
  const evidence = parseArguments(implementation.requires_evidence);
  if (!receipt.check_requires) return receipt.status === 'succeeded' && Number(implementation.requires_count) > 0
    ? m('Conditional proof verified. Input existence was not checked.') : null;
  if (evidence.status === 'unconditional' && receipt.status === 'succeeded' && implementation.requires_count === 0)
    return m('The contract has no preconditions.');
  if (!(Number(implementation.requires_count) > 0)) return null;
  if (evidence.status === 'inconclusive' && receipt.status === 'inconclusive')
    return m('Conditional proof verified. Input existence is inconclusive.');
  if (parseArguments(evidence.native).accepted !== true || !parseArguments(evidence.judgment).statement) return null;
  if (evidence.status === 'empty' && receipt.status === 'failed')
    return m('Conditional proof verified. No input satisfies the preconditions.');
  if (evidence.status !== 'inhabited' || receipt.status !== 'succeeded' || !Array.isArray(evidence.arguments)) return null;
  const inputs = evidence.arguments.map(inputLabel);
  if (inputs.includes(null)) return null;
  return m('Verified input ({inputs})', { inputs: inputs.join(', ') });
}

/** Follow the action chosen by the live host. A kernel refusal alone
 * supplies neither a failing input nor a disproof. */
export function inputAction(receipt: Receipt): Localized | null {
  if (!receipt.check_requires || receipt.kind !== 'proof' || receipt.saved_requires
    || receipt.proof_profile !== 'verum-source-finite/1') return null;
  const hint = parseArguments(receipt.input_diagnostic);
  const report = parseArguments(receipt.proof), binding = parseArguments(report.source);
  if (receipt.proof && (receipt.exit_code !== 0 || binding.sha256 !== receipt.source_hash || binding.declaration !== receipt.declaration
    || report.profile !== receipt.proof_profile)) return null;
  if (hint.status === 'counterexample' && receipt.status === 'failed' && report.status === 'rejected') {
    const example = parseArguments(report.counterexample), obligation = parseArguments(example.obligation);
    if (parseArguments(example.native).accepted !== true || !parseArguments(example.judgment).statement
      || typeof hint.owner !== 'string' || hint.owner !== parseArguments(obligation.owner).declaration
      || !Array.isArray(hint.arguments) || !hint.arguments.every(a => typeof a === 'string')
      || JSON.stringify(hint.arguments) !== JSON.stringify(example.arguments)) return null;
    const call = hint.owner + '(' + hint.arguments.join(', ') + ')';
    if (hint.next_action === 'guard_call' && typeof hint.callee === 'string' && hint.callee === parseArguments(obligation.callee).declaration)
      return m('For {call}, the call to {callee} violates its precondition. Check the arguments before calling it.', { call, callee: hint.callee });
    if (hint.next_action === 'reproduce_input' && obligation.kind === 'function_contract')
      return m('Verified counterexample {call}. Compare the returned value with the highlighted postcondition.', { call });
  }
  if (hint.next_action === 'review_preconditions' && hint.status === 'empty' && receipt.status === 'failed'
    && parseArguments(parseArguments(report.implementation).requires_evidence).status === 'empty')
    return m('Inspect the highlighted requirements together and check that one input satisfies every clause.');
  if (hint.next_action === 'decompose_contract' && ['inconclusive', 'exhausted'].includes(receipt.status))
    return m('The check reached a resource limit. Split the input domain into disjoint cases and verify full coverage.');
  if (hint.next_action === 'inspect_rejection' && receipt.status === 'failed')
    return m('Review the rejected obligation. No counterexample was verified.');
  if (hint.next_action === 'inspect_scope' && receipt.status === 'unsupported')
    return m('Check whether the declaration uses only supported finite inputs and local helpers.');
  if (hint.next_action === 'verify_worker' && receipt.status === 'inconclusive')
    return m('Inspect the checker diagnostics and retry with a matching verifier.');
  return null;
}

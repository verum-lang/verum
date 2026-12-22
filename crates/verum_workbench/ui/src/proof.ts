import { m, type Localized } from './i18n.ts';
import { parseArguments, type Receipt } from './model.ts';
import { sourceByteRange, sourceHash } from './source.ts';

/** The host validates the report; navigation also checks the exact visible text.
 * Callers must recheck the document revision after this asynchronous operation. */
export async function proofSourceRange(receipt: Receipt, span: unknown, path: string, hash: string | null, source: string) {
  const report = parseArguments(receipt.proof), binding = parseArguments(report.source), location = parseArguments(span);
  const outcomes: Record<string, Receipt['status']> = { verified: 'succeeded', rejected: 'failed', unsupported: 'unsupported' };
  if (receipt.saved_requires) return null;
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

// Verify the saved channel independently of the later projection into Verum.
// The approved publication and receipt belong to the reviewer, never the submitted folder.
import { createHash } from 'node:crypto';
import { isDeepStrictEqual } from 'node:util';

export const sha = (value) =>
  createHash('sha256').update(JSON.stringify(value), 'utf8').digest('hex');

export class CaptureError extends Error {
  constructor(reason) {
    super(reason);
    this.reason = reason;
  }
}

function check(ok, reason) {
  if (!ok) throw new CaptureError(reason);
}

function same(actual, expected, reason) {
  check(isDeepStrictEqual(actual, expected), reason);
}

// Called by the capture adapter before it returns the publication acknowledgment.
export function publication({ forecast, offers, offer }, prior) {
  return { prior, forecast: sha(forecast), offers: sha(offers), selected: sha(offer) };
}

// These receipts are held separately. The acquisition runs on a controlled
// channel, so a different, internally consistent reply must still be rejected.
export function receipt({ entry, origin, events }) {
  return sha([entry, origin, events]);
}

export function verifyTrial(prior, pin, trial, approved) {
  const { context, goal } = prior;
  const { entry, forecast, offers, origin } = trial;
  const anchor = approved.publication;
  same(pin, anchor.prior, 'prior_mismatch');
  same(trial.events, ['publish', 'ack', 'read', 'record'], 'event_order');
  same(forecast?.probe, context.probe, 'forecast_probe');
  same(forecast.pin, context.pin, 'forecast_pin');
  same(entry?.pin, forecast.pin, 'entry_pin');
  same(entry.probe, forecast.probe, 'entry_probe');
  check(typeof entry.reply === 'string', 'reply_type');
  same(entry, { pin: context.pin, probe: context.probe, reply: entry.reply }, 'entry_shape');
  check(Array.isArray(offers), 'offers');
  const matches = offers.filter((o) => o?.id === forecast.probe);
  check(matches.length === 1, 'offer_selection');
  const [chosen] = matches;
  same(chosen.owner, context.owner, 'offer_owner');
  same(chosen.text, context.fact, 'offer_text');
  same(chosen.question, context.question, 'offer_question');
  same(chosen.cost, forecast.cost, 'offer_cost');
  same(chosen.available, true, 'offer_unavailable');
  same(sha(chosen), anchor.selected, 'selected_offer_mismatch');
  same(sha(offers), anchor.offers, 'offer_list_mismatch');
  same(sha(forecast), anchor.forecast, 'publication_mismatch');
  same(
    forecast.predictions.map(({ world, observation }) => ({ id: world, signal: observation })),
    prior.predictions,
    'prediction_mismatch',
  );
  same(trial.candidates, goal.candidates, 'candidate_mismatch');

  const questionStart = chosen.text.length + 1;
  const text = chosen.text + ' ' + chosen.question + entry.reply;
  same(origin?.owner, chosen.owner, 'origin_owner');
  same(context.question_start, questionStart, 'prior_question_start');
  same(origin.questionStart, questionStart, 'origin_question_start');
  same(origin.text, text, 'origin_text');
  same(context.synthesize, true, 'synthesis');
  same(
    trial.raw,
    { start: questionStart + chosen.question.length, end: text.length },
    'raw_bounds',
  );
  // Hash the recorded triple, without substituting fields from the forecast.
  const observed = sha([entry.pin, entry.probe, entry.reply]);
  same(trial.observed, observed, 'observed_mismatch');
  const sourcePin = sha(['gst.paid-source/1', observed, origin.owner, text, questionStart, true]);
  same(trial.sourcePin, sourcePin, 'source_pin_mismatch');
  same(receipt(trial), approved.receipt, 'receipt_mismatch');
  same(sha(trial), approved.trial, 'trial_mismatch');
}

/** Reuse a native dialog only after its previous result has been delivered. */
export function dialogPresenter(modal: HTMLDialogElement, connected: () => boolean) {
  let pending: Promise<string> | undefined;
  return async (render: () => void): Promise<string> => {
    if (modal.open) return 'cancel';
    // Closing clears open immediately, but the browser queues the close event.
    // Reopening now would reset returnValue and let that event resolve both prompts.
    if (pending) await pending;
    if (pending || modal.open || !connected()) return 'cancel';
    render();
    modal.returnValue = 'cancel';
    modal.showModal();
    pending = new Promise(resolve => modal.addEventListener('close', () => {
      pending = undefined;
      resolve(modal.returnValue || 'cancel');
    }, { once: true }));
    return pending;
  };
}

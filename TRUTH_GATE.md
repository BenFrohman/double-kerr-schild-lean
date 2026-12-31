# Truth Gate

The Truth Gate is the final gate of this repository: nothing is published or claimed about a Lean result unless it
passes. It exists because a paper or README states its claims in English, so Lean can only compare the written
claims with the development once each claim is independently transcribed in Lean.

* `TruthGate/Semantics.lean` holds, for every locked statement, `formal_claim_<id>` (the type of the Lean theorem),
  `paper_claim_<id>` (an independent transcription of the written claim in Mathlib vocabulary only, carrying the
  verbatim quote, the document path and its sha256), `intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>`
  (proved in both directions, never `Iff.rfl`) and the public theorem `<id>_locked : paper_claim_<id>` (only as
  `.mp` of the Lean theorem).
* `truth-gate.lock.json` pins the hashes of all of these, the document's sha256 and the approval record.
* `scripts/verify-lock.sh --require-approval` (workflow `Truth Gate`) fails on: a missing lock or approval record, a
  hash or document mismatch, an aliased or `rfl` correspondence, a quote not verbatim in the document, `sorry`, `admit`,
  `native_decide`, a custom axiom, a failed `lake build`, or any locked theorem using an axiom other than
  `propext`, `Classical.choice`, `Quot.sound`.
* `scripts/make-lock.py` regenerates the lock. Run it only when a locked statement or the quoted document changes;
  never to make a red gate green.

A statement is never weakened to match a document: if they disagree, the document is corrected.

import Shrincs.Address
import Lean

/-!
  # Axiom audit for the SHRINCS Go proofs

  Checks the transitive axiom dependencies of the SHRINCS triples and their
  pure lemmas against the repository's allowlist: `propext`,
  `Classical.choice`, `Quot.sound`. The code assumptions are the fields of
  `ShrincsCode` and appear as a hypothesis in each theorem's type, never as
  an axiom.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.ShrincsGo.array_window,
      ``Perennial.ShrincsGo.be8,
      ``Perennial.ShrincsGo.be16,
      ``Perennial.ShrincsGo.be32,
      ``Perennial.ShrincsGo.be64,
      ``Perennial.ShrincsGo.beToU16_2,
      ``Perennial.ShrincsGo.beToU64_8,
      ``Perennial.ShrincsGo.bigEndian_global,
      ``Perennial.ShrincsGo.wpPutUint16,
      ``Perennial.ShrincsGo.wpPutUint32,
      ``Perennial.ShrincsGo.wpPutUint64,
      ``Perennial.ShrincsGo.wpUint16,
      ``Perennial.ShrincsGo.wpUint64,
      ``Perennial.ShrincsGo.wpPutUint16At,
      ``Perennial.ShrincsGo.wpPutUint32At,
      ``Perennial.ShrincsGo.wpPutUint64At,
      ``Perennial.ShrincsGo.word1_unbalanced,
      ``Perennial.ShrincsGo.word1_balanced,
      ``Perennial.ShrincsGo.wpNewAddress,
      ``Perennial.ShrincsGo.wpWotsTWHashAddr,
      ``Perennial.ShrincsGo.wpWotsTWPRFAddr,
      ``Perennial.ShrincsGo.wpWotsTWPKAddr,
      ``Perennial.ShrincsGo.wpXmssTreeAddr,
      ``Perennial.ShrincsGo.wpForsTreeAddr,
      ``Perennial.ShrincsGo.wpForsRootsAddr,
      ``Perennial.ShrincsGo.wpForsPRFAddr,
      ``Perennial.ShrincsGo.wpWotsCHashAddr,
      ``Perennial.ShrincsGo.wpWotsCPRFAddr,
      ``Perennial.ShrincsGo.wpWotsCPKAddr,
      ``Perennial.ShrincsGo.wpWotsCGrindAddr,
      ``Perennial.ShrincsGo.wpFxmssTreeAddr] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"

import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxNext

/-!
  # Staging both lax INTEGERs on RV64

  Checked claims:
  * The measured lengths and original bytes govern both copies and all overflow branches.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 2048

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

open Core.SecpParse (shortContent LaxFields compactField keptDigits Faithful)
open BtcLean.Impl.ISA.TokenizerImages
open Short (Args EmptySlot)
open Strict (Route Transfer)
variable [supplied : Core.CallerMemory (BitVec 64)]
  {ptr address array : Word} {hash signature key left right : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g v w z : State} {pad skip : Nat}

/-- After the upper decision both fitting fields reach the normal
compact path, including empty fields. An excessive width on either
side reaches the same clearing block under the original caller. -/
theorem Upper.stage (first : Upper left right pad skip a c d)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (fields : LaxFields signature.dropLast left right pad skip) :
    ∃ e, Staged left right skip a d e := by
  have image := (h.writesBelow (der.scratch.trans first.frame.scratch)).image
    start.memory.inputs.image
  have linked : Linked d.mem := (image.pubKey size).2.2
  by_cases empty : skip + right.length = 0
  · exact first.empty linked empty
  obtain ⟨z, path, held, same, route⟩ := first.scan linked empty fields.right
  by_cases small : right.length ≤ 32
  · rw [ite_eq_left small] at route
    have src := Short.payload first.second.1.bytes
    obtain ⟨u, copy⟩ :=
      Strict.invoke route.2.1 route.1 (image.trace path) size small first.second.1.span
    obtain ⟨pc, keep, saved, frame⟩ := copy.after (same.symm ▸ first.saved)
    have live := held.after keep
    have flag := (keep 8 (by decide)).trans route.2.2
    have changes := first.frame.trans (same ▸ frame)
    change u.pc = coreRV64ParseDerLaxBase + 550 at pc
    by_cases lower : left.length ≤ 32
    · rw [ite_eq_left lower] at flag
      refine ⟨u, ?_, live, saved, changes, ?_⟩
      · rw [ite_eq_right empty, Strict.Route, ite_eq_left small]
        exact ⟨z, u, path, route.1, copy, .refl⟩
      rw [ite_eq_left (And.intro lower small), ite_eq_right empty]
      exact ⟨pc, flag, copy.both (same.symm ▸ first.zero) (same.symm ▸ src)
        (same.symm ▸ first.first lower) lower⟩
    rw [ite_eq_right lower] at flag
    have installed := (h.writesBelow (der.scratch.trans changes.scratch)).image
      start.memory.inputs.image
    obtain ⟨current, access⟩ := (installed.pubKey size).2.2
    obtain ⟨e, back, reset, held', eq⟩ := Strict.marked current access live flag
    rw [← pc] at back
    refine ⟨e, ?_, held', eq.symm ▸ saved, eq.symm ▸ changes, ?_⟩
    · rw [ite_eq_right empty, Strict.Route, ite_eq_left small]
      exact ⟨z, u, path, route.1, copy, back⟩
    rw [ite_eq_right (fun fit => lower fit.1)]
    exact reset
  rw [ite_eq_right small] at route
  refine ⟨z, ?_, held, same.symm ▸ first.saved, same.symm ▸ first.frame, ?_⟩
  · rw [ite_eq_right empty, Strict.Route, ite_eq_right small]
    exact path
  rw [ite_eq_right (fun fit => small fit.2)]
  exact route

/-- Every admitted initializer reaches the two measured decision paths. -/
theorem stage (init : AtCompact a b)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (limit : signature.length ≤ 520)
    (fields : LaxFields signature.dropLast left right pad skip) (reply : CompactReply b c) :
    ∃ d e, Upper left right pad skip a c d ∧ Staged left right skip a d e := by
  obtain ⟨z, first⟩ := reachLower init start h der size limit fields reply
  obtain ⟨d, second⟩ := first.next init start h der size reply
  obtain ⟨e, last⟩ := second.stage start h der size fields
  exact ⟨d, e, second, last⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

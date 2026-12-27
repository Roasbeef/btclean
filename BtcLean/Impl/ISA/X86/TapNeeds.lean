import BtcLean.Impl.ISA.LoopGiven
import BtcLean.Impl.ISA.LoopTapSigns
import BtcLean.Impl.ISA.LoopWrap
import BtcLean.Impl.ISA.X86.MultisigImage
import BtcLean.Impl.ISA.X86.SigAddOpcode

/-!
  # What btcd's x86-64 signature opcodes need from the loop in a tapscript

  The record joins the premises of OP_CHECKSIG and OP_CHECKSIGADD for a loop over
  a tapscript. The premises about the memory follow from the condition `extra` of
  the loop.

  The address zero is not readable. The Taproot verifier compares the pointer of
  a key with nil, so a key of 32 bytes must lie elsewhere.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.X86.SigAdd (addCost)
open BtcLean.Impl.ISA.X86.Taproot (CallTools checkCost signCost)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Sighash (ScriptPathExtension)

/-- The loop runs the tapscript with the leaf hash `leaf` for the input and the annex of the
Script rule. The runtime gets `d` bytes of stack, and the Taproot callees get `e` bytes. The
callees take at most `fee` from the heap, and the services accept `most` bytes. -/
structure TapNeeds (j : Job) (lib : Library) (d e fee most : Nat) (ctx : SpendContext)
    (annex : Option (List UInt8)) (leaf : Hash256) : Prop where
  /-- The script is a tapscript. -/
  tap : j.ctx.sigVersion = .tapscript
  /-- The Script rule checks signatures for the spending transaction and the leaf. -/
  checker : j.ctx.checker = ctx.signatureChecker annex (some leaf)
  /-- The code and the constants. -/
  image : ∀ I m, j.extra I m → Multisig.Image j.p I m
  /-- The code of OP_CHECKSIGADD. -/
  add : ∀ I m, j.extra I m → Linked j.p I m SigAdd.addText
  /-- The removal of an item or of a number from the stack. -/
  pop : ∀ I m, j.extra I m → PopCode j.p lib j.H d I m
  /-- The push of a number. -/
  push : ∀ I m, j.extra I m → PushCode j.p lib j.H d I m
  /-- The callees of the signature check. -/
  tools : ∀ I m, j.extra I m → CallTools j.p lib j.H (8 + e) I m e fee most
  /-- The inputs of the signature hash. -/
  signs : ∀ I m, j.extra I m → TapSigns j.p I m j.pl.vm j.pl.tap ctx annex leaf most
  /-- The BIP340 check allows the signature cache of the engine. -/
  cache : ∀ I m, j.extra I m →
    SigCache.TapCache j.p lib j.H (e + 128) most fee I m (readLE m (j.pl.vm + 88) 8)
  /-- The allocator serves its calls. -/
  makes : GoType.Makes j.p lib j.H d
  /-- The stack covers the frames of the opcodes and all callees. -/
  deep : 1272 + d ≤ j.need ∧ 16 ≤ e ∧ 1664 + e ≤ j.need
  /-- No object lies at the address zero. -/
  zero : ¬j.p.readable 0
  /-- The heap for an opcode with an empty signature: the pops, an error and the push. -/
  empty : j.H.charge 24 + j.H.charge 1 ≤ j.fee ∧ 2 * j.H.charge 24 + j.H.charge 9 ≤ j.fee
  /-- The fee of the loop and the reserve for a check cover a signature check at every position and
  the push of its answer. -/
  price : ∀ pos, checkCost j.H fee ⟨leaf, 0, pos⟩ annex + j.H.charge 1 ≤ j.fee + j.sign ∧
    j.H.charge 24 + (checkCost j.H fee ⟨leaf, 0, pos⟩ annex + j.H.charge 9) ≤ j.fee + j.sign
  /-- With enough heap for one opcode the cache of the type assertion is valid. -/
  cached : ∀ m, j.fee ≤ j.H.room m → writerAssert.Cached j.p j.H m

/-- More heap and more stack do no harm. -/
theorem TapNeeds.raise {j : Job} {lib : Library} {d e fee most F k : Nat} {ctx : SpendContext}
    {annex : Option (List UInt8)} {leaf : Hash256} (h : TapNeeds j lib d e fee most ctx annex leaf)
    (more : j.fee ≤ F) : TapNeeds ((j.pay F).under k) lib d e fee most ctx annex leaf :=
  { h with
    deep := by
      have := h.deep
      change 1272 + d ≤ j.need + k ∧ 16 ≤ e ∧ 1664 + e ≤ j.need + k
      omega
    empty := ⟨h.empty.1.trans more, h.empty.2.trans more⟩
    price := fun pos => ⟨(h.price pos).1.trans (Nat.add_le_add_right more _),
      (h.price pos).2.trans (Nat.add_le_add_right more _)⟩
    cached := fun m le => h.cached m (more.trans le) }

/-- The fee and the reserve for a check pay for both opcodes. Without a signature the fee pays. -/
theorem TapNeeds.pays {j : Job} {lib : Library} {d e fee most : Nat} {ctx : SpendContext}
    {annex : Option (List UInt8)} {leaf : Hash256} (h : TapNeeds j lib d e fee most ctx annex leaf)
    (pos : UInt32) (sig : List UInt8) :
    signCost j.H fee ⟨leaf, 0, pos⟩ annex sig + j.H.charge 1 ≤
        j.fee + (if sig = [] then 0 else j.signing) ∧
      addCost j.H fee ⟨leaf, 0, pos⟩ annex sig ≤ j.fee + (if sig = [] then 0 else j.signing) := by
  unfold addCost signCost
  split
  · have := h.empty
    omega
  · rw [Job.signing, ite_eq_left h.tap]
    exact h.price pos

end BtcLean.Impl.ISA.X86

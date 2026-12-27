import BtcLean.Impl.ISA.RV64.CacheVerifyHeld
import BtcLean.Impl.ISA.RV64.CacheVerifyTexts
import BtcLean.Impl.ISA.Ranges
import BtcLean.Impl.ISA.StackNested

/-!
  # The stack of Core's caching verifiers on RV64

  CachingTransactionSignatureChecker overrides the two functions that verify
  a signature. Both have a frame of 112 bytes. They compute the entry of the
  signature, look it up in the cache and call the function of the base class
  when the cache does not have it.

  Checked claim:
  * One block of the stack gives each callee its environment.
-/

namespace BtcLean.Impl.ISA.RV64.CacheVerify

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Script (SignatureCache)
open Core (CacheSeat)
open CoreSha (Service)
open Hasher (Routine Env)
open StackBlock (Nested Within spots)

/-- The stack block of a verifier without its call of the base class. It holds
the frame of 112 bytes and the stack of the calls that compute the entry, look
it up and store it. The last one needs 4576 bytes. -/
abbrev block : Word × Nat := (18446744073709547040#64, 4688)

/-- The stack that a verifier needs without its call of the base class. -/
structure Stack (p : Permissions) (sp : Word) : Prop where
  /-- The stack pointer has the alignment of the calling convention. -/
  aligned : sp.toNat % 16 = 0
  /-- The block is readable. -/
  read : Span p.readable (sp + block.1) block.2
  /-- The block is writable. -/
  write : Span p.writable (sp + block.1) block.2

variable {p : Permissions} {R E Q : Routine} {sp d cell this a : Word} {m heap : Memory}
  {z y : Word × Nat} {seat : CacheSeat} {cache : SignatureCache} {os rs : List (Word × Nat)}
  {n : Nat}

/-- A range of the block can be accessed. -/
theorem Stack.part {ok : Word → Prop} (h : Span ok (sp + block.1) block.2) (o : Word) (n : Nat)
    (fit : (o - block.1).toNat + n ≤ block.2) : Span ok (sp + o) n := by
  have := h.field (o - block.1).toNat n fit
  rwa [StackBlock.rebase block] at this

/-- Every range of the block is writable. -/
theorem Stack.own (h : Stack p sp) (fit : Within block os) :
    ∀ q ∈ spots sp os, Span p.writable q.1 q.2 := by
  intro q mem
  obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
  exact Stack.part h.write o.1 o.2 (fit o inside)

/-- The 4 KiB below the frame can be used. -/
theorem Stack.low (h : Stack p sp) : Span p.readable (sp + 18446744073709547520#64) 4096 ∧
    Span p.writable (sp + 18446744073709547520#64) 4096 :=
  ⟨Stack.part h.read _ _ (by decide), Stack.part h.write _ _ (by decide)⟩

/-- Listed offsets lie in the block. -/
theorem block_part (fit : Within block os) {q : Word × Nat} (mem : q ∈ spots sp os) :
    Part q (sp + block.1, block.2) := by
  obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
  have := Part.at_ (s := (sp + block.1, block.2)) (o.1 - block.1) o.2 (fit o inside)
  rwa [BitVec.add_assoc, BitVec.add_comm block.1, BitVec.sub_add_cancel] at this

/-- The environment of a routine whose frame starts at offset `d`. -/
theorem Stack.env (h : Stack p sp)
    (text : Mapped Q.base Q.code m ∧ TextAccess p Q.base Q.code.size)
    (services : ∀ k : Service, Mapped k.base k.code m ∧ TextAccess p k.base k.code.size)
    (fit : Nested block Q.zone d) (even : d.toNat % 16 = 0) : Env Q p (sp + d) m := by
  have shift : sp + d + Eval.WitnessHash.below.1 = sp + (d + Eval.WitnessHash.below.1) :=
    BitVec.add_assoc ..
  refine ⟨text, services, ?_, ?_, ?_⟩
  · have := h.aligned
    rw [BitVec.toNat_add]
    omega
  · rw [shift]; exact Stack.part h.read _ _ fit
  · rw [shift]; exact Stack.part h.write _ _ fit

end BtcLean.Impl.ISA.RV64.CacheVerify

import BtcLean.Impl.ISA.X86.CoreShaStack
import BtcLean.Impl.ISA.X86.CoreShortHash.Finalize
import BtcLean.Impl.ISA.X86.CoreShortHash.Fresh

/-!
  # Core's SHA-1 and RIPEMD-160 meet their contract on x86-64

  The proofs about EvalScript assume a contract for the constructor, Write and
  Finalize of both classes. This file proves the contract from the code.

  Checked claims:
  * `leads_service`: from every state that the contract admits, the code of the
    function runs to a state that the contract allows.
-/

namespace BtcLean.Impl.ISA.X86.CoreShortHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.Sha (slice_length)
open CoreSha (stack_part stack_apart stack_changes)
open Wide

variable {p : Permissions} {lib : Library} {s : State}

/-- The entries of the six functions. -/
def entries : List Word := [Service.construct, .write, .finalize].flatMap fun k =>
  [k.base .ripemd160, k.base .sha1]

/-- The code of the six functions meets the contract. -/
theorem leads_service (prog : ∀ h, Program h p s.fsBase s.mem)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (ready : (library p).ready s) :
    Leads p lib s ((library p).reply s) := by
  obtain ⟨k, h, pc, entry, -, ⟨own, below⟩, ⟨own', -⟩, needs⟩ := ready
  have object : Owned (reads p) (writes p) 1 (s.regs 7, 96) := ⟨⟨Nat.mod_one _, own⟩, own'⟩
  have link := entry.link.2
  have df : Forward s.regs := entry.direction
  have top : Shown (reads p) 8 (s.regs 4, 8) :=
    ⟨by have := entry.aligned; dsimp only; omega, entry.link.1⟩
  have stackOf (d : Nat) := stack_part entry.aligned entry.scratch.1 entry.scratch.2 d
  have done {rs : List (Word × Nat)} {out : (Nat → Word) → Memory → Prop} (d : Nat)
      (run : Leads p lib ⟨k.base h, s.regs, s.flags, s.mem, s.fsBase⟩
        (Returned saved ⟨k.base h, s.regs, s.flags, s.mem, s.fsBase⟩ rs out))
      (le : d ≤ 4096) (sub : ∀ r ∈ rs, r = (s.regs 4 - BitVec.ofNat 64 d, d) ∨ r ∈ k.writes s)
      (top : (s.regs 4 - 4096, 4096) ∈ k.writes s)
      (effect : ∀ t : State, out t.regs t.mem → k.effect s t h) :
      Leads p lib s ((library p).reply s) := by
    have start : s = ⟨k.base h, s.regs, s.flags, s.mem, s.fsBase⟩ := by rw [← pc]
    rw [start]
    refine run.mono fun t ret => ⟨⟨ret.pc, ret.top, ret.kept, ret.tls, ret.direction⟩,
      fun j g at_ => ?_⟩
    obtain ⟨rfl, rfl⟩ := Service.base_inj at_
    exact ⟨stack_changes d le ret.changes sub top, effect t ret.out⟩
  cases k with
  | construct =>
    exact done 24 (leads_construct h (prog h) link df (stackOf 24 (by decide) rfl) top object
      (stack_apart below 24 (by decide))) (by decide) (by simp [Service.writes])
      (by simp [Service.writes]) fun t held => held
  | write =>
    obtain ⟨empty, ⟨source, below'⟩, gap⟩ := needs
    exact done 216 (leads_write (prog h) keep link df (stackOf 216 (by decide) rfl) top object
      ⟨Nat.mod_one _, source⟩ (by simp) (stack_apart below 216 (by decide))
      (stack_apart below' 216 (by decide)) (.of_reads gap)) (by decide)
      (by simp [Service.writes]) (by simp [Service.writes]) fun t ⟨result, taken⟩ =>
        ⟨empty.taken taken ((Nat.zero_add _).trans_lt
          ((slice_length _ _ _).trans_lt (s.regs 2).isLt)), result⟩
  | finalize =>
    obtain ⟨⟨target, below'⟩, gap⟩ := needs
    exact done 264 (leads_finalize (prog h) keep link df (stackOf 264 (by decide) rfl) top object
      ⟨⟨Nat.mod_one _, target⟩, target⟩ (stack_apart below 264 (by decide))
      (stack_apart below' 264 (by decide)) (.of_reads gap)) (by decide)
      (by simp [Service.writes]) (by simp [Service.writes]) fun t held => held

end BtcLean.Impl.ISA.X86.CoreShortHash

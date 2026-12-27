import BtcLean.Impl.ISA.RV64.CoreShaStack
import BtcLean.Impl.ISA.RV64.CoreShortHash.Finalize
import BtcLean.Impl.ISA.RV64.CoreShortHash.Fresh
import BtcLean.Impl.ISA.RV64.WideServices

/-!
  # Core's SHA-1 and RIPEMD-160 meet their contract on RV64

  The proofs about EvalScript assume a contract for the constructor, Write and
  Finalize of both classes. This file proves the contract from the code.

  Checked claims:
  * `leads_service`: from every state that the contract admits, the code of the
    function runs to a state that the contract allows.
-/

namespace BtcLean.Impl.ISA.RV64.CoreShortHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.Sha (slice_length)
open CoreSha (stack_part stack_apart stack_changes)
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {s : State}

/-- The entries of the six functions. -/
def entries : List Word := [Service.construct, .write, .finalize].flatMap fun k =>
  [k.base .ripemd160, k.base .sha1]

/-- The code of the six functions meets the contract. -/
theorem leads_service (prog : ∀ h, Program h p cell s.mem)
    (cover : lib.Covers (CoreSha256.helpers p)) (keep : Contained p lib)
    (ready : (library p).ready s) :
    Leads p lib s ((library p).reply s) := by
  obtain ⟨k, h, pc, -, ⟨top, link, read, write⟩, aligned, ⟨own, below⟩, ⟨own', -⟩, needs⟩ := ready
  have object : Owned p.readable p.writable 8 (s.regs 10, 96) := ⟨⟨aligned, own⟩, own'⟩
  have stackOf (d : Nat) := stack_part top read write d
  have done {rs : List (Word × Nat)} {out : (Nat → Word) → Memory → Prop} (d : Nat)
      (run : Leads p lib ⟨k.base h, s.regs, s.mem⟩ (Returned ⟨k.base h, s.regs, s.mem⟩ rs out))
      (le : d ≤ 4096) (sub : ∀ r ∈ rs, r = (s.regs 2 - BitVec.ofNat 64 d, d) ∨ r ∈ k.writes s)
      (top : (s.regs 2 - 4096, 4096) ∈ k.writes s)
      (effect : ∀ t : State, out t.regs t.mem → k.effect s t h) :
      Leads p lib s ((library p).reply s) := by
    have start : s = ⟨k.base h, s.regs, s.mem⟩ := by rw [← pc]
    rw [start]
    refine run.mono fun t ret => ⟨⟨ret.pc, ret.top, ret.kept⟩, fun j g at_ => ?_⟩
    obtain ⟨rfl, rfl⟩ := Service.base_inj at_
    exact ⟨stack_changes d le ret.changes sub top, effect t ret.out⟩
  cases k with
  | construct =>
    exact done 32 (leads_construct h (prog h) link (stackOf 32 (by decide) rfl) object
      (stack_apart below 32 (by decide))) (by decide) (by simp [Service.writes])
      (by simp [Service.writes]) fun t held => held
  | write =>
    obtain ⟨empty, ⟨source, below'⟩, gap⟩ := needs
    exact done 1104 (leads_write (prog h) cover keep link (stackOf 1104 (by decide) rfl) object
      ⟨Nat.mod_one _, source⟩ (by simp) (stack_apart below 1104 (by decide))
      (stack_apart below' 1104 (by decide)) (.of_reads gap)) (by decide)
      (by simp [Service.writes]) (by simp [Service.writes]) fun t ⟨result, taken⟩ =>
        ⟨empty.taken taken ((Nat.zero_add _).trans_lt
          ((slice_length _ _ _).trans_lt (s.regs 12).isLt)), result⟩
  | finalize =>
    obtain ⟨⟨target, below'⟩, gap⟩ := needs
    exact done 1200 (leads_finalize (prog h) cover keep link (stackOf 1200 (by decide) rfl) object
      ⟨⟨Nat.mod_one _, target⟩, target⟩ (stack_apart below 1200 (by decide))
      (stack_apart below' 1200 (by decide)) (.of_reads gap)) (by decide)
      (by simp [Service.writes]) (by simp [Service.writes]) fun t held => held

end BtcLean.Impl.ISA.RV64.CoreShortHash

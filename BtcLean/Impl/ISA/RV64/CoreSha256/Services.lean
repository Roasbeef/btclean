import BtcLean.Impl.ISA.RV64.CoreSha256.Finalize
import BtcLean.Impl.ISA.RV64.CoreSha256.Fresh
import BtcLean.Impl.ISA.RV64.CoreSha256.Output
import BtcLean.Impl.ISA.RV64.CoreShaLibrary
import BtcLean.Impl.ISA.RV64.CoreShaStack
import BtcLean.Impl.ISA.RV64.WideServices

/-!
  # Core's hash functions meet their contract on RV64

  The proofs about SignatureHash and its callers assume a contract for six
  functions around `CSHA256`. This file proves the contract from the code.

  Checked claims:
  * `leads_service`: from every state that the contract admits, the code of the
    function runs to a state that the contract allows.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Core.Bip143 (scriptLength scriptData)
open CoreSha (Service Entry Receiver stack_part stack_apart stack_changes)
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {s : State} {k : Service}

/-- The entries of the functions with proved code. -/
def entries : List Word := [Service.construct.base, Service.write.base, Service.finalize.base,
  Service.reset.base, Service.count.base, Service.output.base]

private theorem stackOf (h : Entry p s k) (d : Nat) (le : d ≤ 4096) (even : d % 16 = 0) :
    Owned p.readable p.writable 16 (s.regs 2 - BitVec.ofNat 64 d, d) :=
  stack_part h.aligned h.scratch.1 h.scratch.2 d le even

private theorem receiverOf (h : Receiver p s) : Owned p.readable p.writable 8 (s.regs 10, 104) :=
  ⟨⟨h.1, h.2.1⟩, h.2.2.1⟩

/-- A state that the contract allows after a call of the service `k`. -/
private theorem reply {t : State} (entry : Entry p s k) (back : CoreSha.Back s t)
    (changes : Changes (k.writes s) s.mem t.mem) (effect : k.effect s t) :
    (CoreSha.library p).reply s t := by
  refine ⟨back, fun j pc => ?_⟩
  obtain rfl := Service.base_inj (entry.pc.symm.trans pc)
  exact ⟨changes, effect⟩

/-- The code of the six functions meets the contract. -/
theorem leads_service (prog : Program p cell s.mem) (cover : lib.Covers (helpers p))
    (keep : Contained p lib) (ready : (CoreSha.library p).ready s) (own : s.pc ∈ entries) :
    Leads p lib s ((CoreSha.library p).reply s) := by
  obtain ⟨k, entry, needs⟩ := ready
  have done {rs : List (Word × Nat)} {out : (Nat → Word) → Memory → Prop} (d : Nat)
      (run : Leads p lib ⟨k.base, s.regs, s.mem⟩ (Returned ⟨k.base, s.regs, s.mem⟩ rs out))
      (le : d ≤ 4096) (sub : ∀ r ∈ rs, r = (s.regs 2 - BitVec.ofNat 64 d, d) ∨ r ∈ k.writes s)
      (top : (s.regs 2 - 4096, 4096) ∈ k.writes s)
      (effect : ∀ t : State, out t.regs t.mem → k.effect s t) :
      Leads p lib s ((CoreSha.library p).reply s) := by
    have start : s = ⟨k.base, s.regs, s.mem⟩ := by rw [← entry.pc]
    rw [start]
    refine run.mono fun t h => ?_
    have := reply (t := t) entry ⟨h.pc, h.top, h.kept⟩ (stack_changes d le h.changes sub top)
      (effect t h.out)
    rwa [start] at this
  have link := entry.link
  cases k with
  | construct =>
    exact done 32 (leads_construct prog link (stackOf entry 32 (by decide) rfl) (receiverOf needs)
      (stack_apart needs.2.2.2 32 (by decide))) (by decide) (by simp [Service.writes])
      (by simp [Service.writes]) fun t h => h.2
  | reset =>
    exact done 32 (leads_reset prog link (stackOf entry 32 (by decide) rfl) (receiverOf needs)
      (stack_apart needs.2.2.2 32 (by decide))) (by decide) (by simp [Service.writes])
      (by simp [Service.writes]) fun t h => ⟨h.2, h.1⟩
  | write =>
    obtain ⟨object, read, gap, below⟩ := needs
    exact done 1104 (leads_write prog cover keep link (stackOf entry 1104 (by decide) rfl)
      (receiverOf object) ⟨Nat.mod_one _, read⟩ (by simp)
      (stack_apart object.2.2.2 1104 (by decide)) (stack_apart below 1104 (by decide))
      (.of_reads gap)) (by decide) (by simp [Service.writes]) (by simp [Service.writes])
      fun t h => ⟨h.2.absorbed, h.1⟩
  | count =>
    exact done 1168 (leads_count prog cover keep link (stackOf entry 1168 (by decide) rfl)
      (receiverOf needs) (stack_apart needs.2.2.2 1168 (by decide))) (by decide)
      (by simp [Service.writes]) (by simp [Service.writes]) fun t h => h.absorbed
  | output =>
    obtain ⟨object, even, ⟨read, gap, below⟩, read', gap', below'⟩ := needs
    exact done 1216 (leads_output prog cover keep link (stackOf entry 1216 (by decide) rfl)
      (receiverOf object) ⟨even, read⟩ ⟨Nat.mod_one _, read'⟩
      (stack_apart object.2.2.2 1216 (by decide)) (stack_apart below 1216 (by decide))
      (stack_apart below' 1216 (by decide)) (.of_reads gap) (.of_reads gap')) (by decide)
      (by simp [Service.writes]) (by simp [Service.writes]) fun t h => h.absorbed
  | finalize =>
    obtain ⟨object, write, gap, below⟩ := needs
    exact done 1200 (leads_finalize prog cover keep link (stackOf entry 1200 (by decide) rfl)
      (receiverOf object) ⟨⟨Nat.mod_one _, write⟩, write⟩
      (stack_apart object.2.2.2 1200 (by decide)) (stack_apart below 1200 (by decide))
      (.of_reads gap)) (by decide) (by simp [Service.writes]) (by simp [Service.writes])
      fun t h => h
  | copy => exact absurd (entry.pc ▸ own) (by decide)
  | fill => exact absurd (entry.pc ▸ own) (by decide)

end BtcLean.Impl.ISA.RV64.CoreSha256

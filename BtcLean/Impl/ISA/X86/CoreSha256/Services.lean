import BtcLean.Impl.ISA.X86.CoreSha256.Finalize
import BtcLean.Impl.ISA.X86.CoreSha256.Fresh
import BtcLean.Impl.ISA.X86.CoreSha256.Output
import BtcLean.Impl.ISA.X86.CoreShaLibrary
import BtcLean.Impl.ISA.X86.CoreShaStack

/-!
  # Core's hash functions meet their contract on x86-64

  The proofs about SignatureHash and its callers assume a contract for six
  functions around `CSHA256`. This file proves the contract from the code.

  Checked claims:
  * `leads_service`: from every state that the contract admits, the code of the
    function runs to a state that the contract allows.
-/

namespace BtcLean.Impl.ISA.X86.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Core.Bip143 (scriptLength scriptData)
open CoreSha (Service Entry stack_part stack_apart stack_changes)
open Wide

variable {p : Permissions} {lib : Library} {s : State} {k : Service}

/-- The entries of the functions with proved code. -/
def entries : List Word := [Service.construct.base, Service.write.base, Service.finalize.base,
  Service.reset.base, Service.count.base, Service.output.base]

private theorem stackOf (h : Entry p s k) (d : Nat) (le : d ≤ 4096) (even : d % 16 = 8) :
    Owned (reads p) (writes p) 16 (s.regs 4 - BitVec.ofNat 64 d, d) :=
  stack_part h.aligned h.scratch.1 h.scratch.2 d le even

private theorem topOf (h : Entry p s k) : Shown (reads p) 8 (s.regs 4, 8) :=
  ⟨by have := h.aligned; dsimp only; omega, h.link.1⟩

private theorem receiverOf (h : Entry p s k) : Owned (reads p) (writes p) 1 (s.regs 7, 104) :=
  ⟨⟨Nat.mod_one _, h.receiver.1⟩, h.receiver.2.1⟩

/-- A state that the contract allows after a call of the service `k`. -/
private theorem reply {t : State} (entry : Entry p s k) (back : CoreSha.Back s t)
    (changes : Changes (k.writes s) s.mem t.mem) (effect : k.effect s t) :
    (CoreSha.library p).reply s t := by
  refine ⟨back, fun j pc => ?_⟩
  obtain rfl := Service.base_inj (entry.pc.symm.trans pc)
  exact ⟨changes, effect⟩

/-- The code of the six functions meets the contract. -/
theorem leads_service (prog : Program p s.fsBase s.mem) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (ready : (CoreSha.library p).ready s) :
    Leads p lib s ((CoreSha.library p).reply s) := by
  obtain ⟨k, entry, needs⟩ := ready
  have done {rs : List (Word × Nat)} {out : (Nat → Word) → Memory → Prop} (d : Nat)
      (run : Leads p lib ⟨k.base, s.regs, s.flags, s.mem, s.fsBase⟩
        (Returned saved ⟨k.base, s.regs, s.flags, s.mem, s.fsBase⟩ rs out))
      (le : d ≤ 4096) (sub : ∀ r ∈ rs, r = (s.regs 4 - BitVec.ofNat 64 d, d) ∨ r ∈ k.writes s)
      (top : (s.regs 4 - 4096, 4096) ∈ k.writes s)
      (effect : ∀ t : State, out t.regs t.mem → k.effect s t) :
      Leads p lib s ((CoreSha.library p).reply s) := by
    have start : s = ⟨k.base, s.regs, s.flags, s.mem, s.fsBase⟩ := by rw [← entry.pc]
    rw [start]
    refine run.mono fun t h => ?_
    have := reply (t := t) entry ⟨h.pc, h.top, h.kept, h.tls, h.direction⟩
      (stack_changes d le h.changes sub top) (effect t h.out)
    rwa [start] at this
  have link := entry.link.2
  have df : Forward s.regs := entry.direction
  have top := topOf entry
  have object := receiverOf entry
  have away := entry.receiver.2.2
  cases k with
  | construct =>
    exact done 24 (leads_construct prog link df (stackOf entry 24 (by decide) rfl) top object
      (stack_apart away 24 (by decide))) (by decide) (by simp [Service.writes])
      (by simp [Service.writes]) fun t h => h
  | reset =>
    exact done 24 (leads_reset prog link df (stackOf entry 24 (by decide) rfl) top object
      (stack_apart away 24 (by decide))) (by decide) (by simp [Service.writes])
      (by simp [Service.writes]) fun t h => ⟨h.2, h.1⟩
  | write =>
    obtain ⟨read, gap, below⟩ := needs
    exact done 1096 (leads_write prog cover keep link df (stackOf entry 1096 (by decide) rfl) top
      object ⟨Nat.mod_one _, read⟩ (by simp) (stack_apart away 1096 (by decide))
      (stack_apart below 1096 (by decide)) (.of_reads gap)) (by decide) (by simp [Service.writes])
      (by simp [Service.writes]) fun t h => ⟨h.2.absorbed, h.1⟩
  | count =>
    exact done 1160 (leads_count prog cover keep link df (stackOf entry 1160 (by decide) rfl) top
      object (stack_apart away 1160 (by decide))) (by decide) (by simp [Service.writes])
      (by simp [Service.writes]) fun t h => h.absorbed
  | output =>
    obtain ⟨⟨read, gap, below⟩, read', gap', below'⟩ := needs
    exact done 1208 (leads_output prog cover keep link df (stackOf entry 1208 (by decide) rfl) top
      object ⟨Nat.mod_one _, read⟩ ⟨Nat.mod_one _, read'⟩ (stack_apart away 1208 (by decide))
      (stack_apart below 1208 (by decide)) (stack_apart below' 1208 (by decide)) (.of_reads gap)
      (.of_reads gap')) (by decide) (by simp [Service.writes]) (by simp [Service.writes])
      fun t h => h.absorbed
  | finalize =>
    obtain ⟨write, gap, below⟩ := needs
    exact done 1144 (leads_finalize prog cover keep link df (stackOf entry 1144 (by decide) rfl)
      top object ⟨⟨Nat.mod_one _, write⟩, write⟩ (stack_apart away 1144 (by decide))
      (stack_apart below 1144 (by decide)) (.of_reads gap)) (by decide) (by simp [Service.writes])
      (by simp [Service.writes]) fun t h => h

end BtcLean.Impl.ISA.X86.CoreSha256

import BtcLean.Impl.ISA.RV64.CoreSha256.Finalize
import BtcLean.Impl.ISA.RV64.CoreSha256.Fresh
import BtcLean.Impl.ISA.RV64.CoreSha256.Output
import BtcLean.Impl.ISA.RV64.CoreShaLibrary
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
open CoreSha (Service Entry Below Source Receiver)
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {s : State} {k : Service} {a : Word}
  {n d : Nat}

/-- The entries of the functions with proved code. -/
def entries : List Word := [Service.construct.base, Service.write.base, Service.finalize.base,
  Service.reset.base, Service.count.base, Service.output.base]

/-- A part of the stack that the contract grants. -/
private theorem stackOf (h : Entry p s k) (d : Nat) (le : d ≤ 4096) (even : d % 16 = 0) :
    Owned p.readable p.writable 16 (s.regs 2 - BitVec.ofNat 64 d, d) := by
  have top := h.aligned
  have at_ : s.regs 2 - BitVec.ofNat 64 d = s.regs 2 - 4096 + BitVec.ofNat 64 (4096 - d) := by
    generalize s.regs 2 = sp
    bv_omega
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> dsimp only
  · generalize s.regs 2 = sp at *
    bv_omega
  · exact at_ ▸ h.scratch.1.field (4096 - d) d (by omega)
  · exact at_ ▸ h.scratch.2.field (4096 - d) d (by omega)

/-- It is apart from everything that is apart from the whole stack. -/
private theorem apartOf (h : Below s a n) (d : Nat) (le : d ≤ 4096) :
    Apart (s.regs 2 - BitVec.ofNat 64 d, d) (a, n) := by
  refine (Apart.of_reads (r := (a, n)) h).mono fun x hit => ?_
  simp only [Hits] at hit ⊢
  generalize s.regs 2 = sp at *
  bv_omega

private theorem receiverOf (h : Receiver p s) : Owned p.readable p.writable 8 (s.regs 10, 104) :=
  ⟨⟨h.1, h.2.1⟩, h.2.2.1⟩

/-- The changes of the code are changes that the contract allows. -/
private theorem allowed {rs qs : List (Word × Nat)} {t : State} (d : Nat) (le : d ≤ 4096)
    (h : Changes rs s.mem t.mem)
    (sub : ∀ r ∈ rs, r = (s.regs 2 - BitVec.ofNat 64 d, d) ∨ r ∈ qs)
    (top : (s.regs 2 - 4096, 4096) ∈ qs) : Changes qs s.mem t.mem := by
  refine h.parts fun r mem => ?_
  rcases sub r mem with rfl | mem
  · refine ⟨_, top, fun x hit => ?_⟩
    simp only [Hits] at hit ⊢
    generalize s.regs 2 = sp at *
    bv_omega
  · exact ⟨r, mem, .refl⟩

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
    have := reply (t := t) entry ⟨h.pc, h.top, h.kept⟩ (allowed d le h.changes sub top)
      (effect t h.out)
    rwa [start] at this
  have link := entry.link
  cases k with
  | construct =>
    exact done 32 (leads_construct prog link (stackOf entry 32 (by decide) rfl) (receiverOf needs)
      (apartOf needs.2.2.2 32 (by decide))) (by decide) (by simp [Service.writes])
      (by simp [Service.writes]) fun t h => h.2
  | reset =>
    exact done 32 (leads_reset prog link (stackOf entry 32 (by decide) rfl) (receiverOf needs)
      (apartOf needs.2.2.2 32 (by decide))) (by decide) (by simp [Service.writes])
      (by simp [Service.writes]) fun t h => ⟨h.2, h.1⟩
  | write =>
    obtain ⟨object, read, gap, below⟩ := needs
    exact done 1104 (leads_write prog cover keep link (stackOf entry 1104 (by decide) rfl)
      (receiverOf object) ⟨Nat.mod_one _, read⟩ (by simp)
      (apartOf object.2.2.2 1104 (by decide)) (apartOf below 1104 (by decide)) (.of_reads gap))
      (by decide) (by simp [Service.writes]) (by simp [Service.writes])
      fun t h => ⟨h.2.absorbed, h.1⟩
  | count =>
    exact done 1168 (leads_count prog cover keep link (stackOf entry 1168 (by decide) rfl)
      (receiverOf needs) (apartOf needs.2.2.2 1168 (by decide))) (by decide)
      (by simp [Service.writes]) (by simp [Service.writes]) fun t h => h.absorbed
  | output =>
    obtain ⟨object, even, ⟨read, gap, below⟩, read', gap', below'⟩ := needs
    exact done 1216 (leads_output prog cover keep link (stackOf entry 1216 (by decide) rfl)
      (receiverOf object) ⟨even, read⟩ ⟨Nat.mod_one _, read'⟩
      (apartOf object.2.2.2 1216 (by decide)) (apartOf below 1216 (by decide))
      (apartOf below' 1216 (by decide)) (.of_reads gap) (.of_reads gap')) (by decide)
      (by simp [Service.writes]) (by simp [Service.writes]) fun t h => h.absorbed
  | finalize =>
    obtain ⟨object, write, gap, below⟩ := needs
    exact done 1200 (leads_finalize prog cover keep link (stackOf entry 1200 (by decide) rfl)
      (receiverOf object) ⟨⟨Nat.mod_one _, write⟩, write⟩
      (apartOf object.2.2.2 1200 (by decide)) (apartOf below 1200 (by decide)) (.of_reads gap))
      (by decide) (by simp [Service.writes]) (by simp [Service.writes]) fun t h => h
  | copy => exact absurd (entry.pc ▸ own) (by decide)
  | fill => exact absurd (entry.pc ▸ own) (by decide)

end BtcLean.Impl.ISA.RV64.CoreSha256

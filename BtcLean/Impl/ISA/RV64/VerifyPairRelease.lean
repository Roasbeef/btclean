import BtcLean.Impl.ISA.RV64.VerifyPairDrop

/-!
  # The two-item destructor in RV64 VerifyScript

  The first release preserves both headers and the second payload.
  After the second release only the header array remains. The final
  release leaves the caller's live set and saved registers.

  Checked claims:
  * Each call passes the original allocation address and byte size.
  * No release requires its own allocation to remain readable.
  * The linked epilogue returns the verdict obtained before cleanup.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Payload (withBuffer bufferLive freshPrior)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m heap : Memory}
  {base sp guard canary verdict buf cap fresh link ptr size array addr last limit : Word}
  {live keep : Word → Prop} {response : State → Option State} {s t u v : State}
  {n k : Nat}

/-- Cleanup starts with the two non-null allocations in push order
and their 48-byte array. The header end equals its capacity. -/
structure TwoItems (p : Permissions) (live : Word → Prop) (m : Memory)
    (sp array ptr addr : Word) (n k : Nat) : Prop where
  /-- The outer header occupies the verifier's main stack slots. -/
  stack : Output.Header m (sp + 56) array (array + 48) (array + 48)
  /-- The first element retains its original address and capacity. -/
  first : Output.Header m array ptr (ptr + word n) (ptr + word n)
  /-- The second element owns a separate buffer. -/
  second : Output.Header m (array + 24) addr (addr + word k) (addr + word k)
  /-- The first payload is separate from caller-owned bytes. -/
  data : Heap.Fresh live p.readable p.writable 0 0 ptr n
  /-- The new array holds both element headers. -/
  slots : Heap.Fresh (withBuffer live ptr n) p.readable p.writable 0 0 array 48
  /-- The second payload is separate from every earlier allocation. -/
  top : Heap.Fresh (withBuffer (withBuffer live ptr n) array 48) p.readable p.writable 0 0 addr k

/-- After releasing the first payload the array and last item stay live. -/
abbrev pairRemaining (live : Word → Prop) (array addr : Word) (k : Nat) : Word → Prop :=
  withBuffer (withBuffer live array 48) addr k

/-- At each release the allocation being destroyed is outside the
corresponding live set. The first response keeps both header slots. -/
theorem TwoItems.regions (h : TwoItems p live m sp array ptr addr n k) :
    Span (pairRemaining live array addr k) array 48 ∧
    Span (fun x => ¬pairRemaining live array addr k x) ptr n ∧
    Span (fun x => ¬withBuffer live array 48 x) addr k ∧
    Span (fun x => ¬live x) array 48 := by
  have arr : Heap.Fresh live p.readable p.writable 0 0 array 48 :=
    freshPrior h.slots (fun _ old => .inl old)
  have src := bufferLive h.data
  have one := h.slots.apart src
  have two := h.top.apart (src.mono fun _ hx => .inl hx)
  refine ⟨(bufferLive arr).mono (fun _ hx => .inl hx), ⟨src.1, ?_⟩,
    ⟨h.top.2.1.1, ?_⟩, arr.2.1.1, arr.1.2.2.2⟩
  · intro i hi member
    rcases member with (old | slot) | byte
    · exact h.data.1.2.2.2 i hi old
    · exact (Nat.not_lt_of_ge (one i hi)) slot
    · exact (Nat.not_lt_of_ge (two i hi)) byte
  · intro i hi member
    exact h.top.1.2.2.2 i hi (member.imp_left .inl)

/-- All three sized deletes must answer at their reached requests.
The contract protects the remaining allocations after each call. -/
def PairReleases (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp array ptr addr : Word) (n k : Nat) (s : State) : Prop :=
  let both := pairRemaining live array addr k
  let headers := withBuffer live array 48
  (Span (fun x => ¬both x) ptr n →
    DeleteResponse p both response base sp 448 ptr (word n) s) ∧
  ∀ t, ViaDelete p both response base sp 448 ptr (word n) s t → t.pc = base + 448 →
    (Span (fun x => ¬headers x) addr k →
      DeleteResponse p headers response base sp 448 addr (word k) t) ∧
    ∀ u, ViaDelete p headers response base sp 448 addr (word k) t u → u.pc = base + 448 →
      Span (fun x => ¬live x) array 48 → DeleteResponse p live response base sp 472 array 48 u

/-- The reached release sequence consists of the two payloads in
push order followed by the full 48-byte array. -/
def PairDeleted (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp array ptr addr : Word) (n k : Nat) (s v : State) : Prop :=
  ∃ t u, ViaDelete p (pairRemaining live array addr k) response base sp 448 ptr (word n) s t ∧
    ViaDelete p (withBuffer live array 48) response base sp 448 addr (word k) t u ∧
    ViaDelete p live response base sp 472 array 48 u v

/-- The empty saved stack leads directly to the first payload of
the two-item main stack. -/
theorem TwoItems.start (h : TwoItems p live s.mem sp array ptr addr n k)
    (env : Cleanup p live base sp guard canary r s.mem)
    (pc : s.pc = base + 380) (state : Leaving r sp guard verdict s.regs)
    (empty : s.regs 23 = 0) (finish : s.regs 22 = 0) :
    CheckedArrives p s (SelectedPayload base sp guard verdict array (array + 48) ptr r s.mem) := by
  obtain ⟨loc, rs, m⟩ := s
  dsimp only at pc state empty finish env h
  subst loc
  obtain ⟨⟨site, regs, out⟩, trace, here, same, held⟩ :=
    skipCopy env.code.1 state empty finish env.code.2.1
  dsimp only at here same held
  subst site out
  have align : array.toNat % 8 = 0 := by have := h.slots.2.2.1; omega
  have top : sp.toNat % 8 = 0 := by have := env.aligned; omega
  have last := h.stack.2.1
  rw [BitVec.add_assoc] at last
  obtain ⟨t, next, dest, mem, leave, cur, stop, value⟩ :=
    destroyFirst env.code.1 env.frame.1 top held h.stack.1 last (by simp)
      ⟨align, by simpa using h.slots.1.2.1.field 0 8 (by decide)⟩ h.first.1 env.code.2.1
  rw [ite_eq_right h.data.1.1] at dest
  exact ⟨t, trace.trans next, dest, mem, leave, cur, stop, value⟩

end BtcLean.Impl.ISA.RV64.Verify

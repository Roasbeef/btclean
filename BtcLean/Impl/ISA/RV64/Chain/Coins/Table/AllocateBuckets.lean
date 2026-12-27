import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateBuckets.Refill
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.RowAt

/-!
# A new bucket array of a coin cache on RV64

`_M_allocate_buckets` gets the memory of the array from the pool or from `operator new` and
clears it.

Checked claims:

* `leads_allocateBuckets`: the function returns an array of empty buckets that was not in use. The
  rest of the pool keeps its description, and the cells in use keep their bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P b cell : Word}
  {cells free : List (Word × Nat)} {rest : Word × Nat} {links chunks : List (Word × Nat)}
  {n : Nat} {r u : Nat → Word} {m heap out : Memory}

/-- What the function returns. -/
def NewArray (p : Permissions) (H : Heap (Data p)) (P : Word) (cells free : List (Word × Nat))
    (rest : Word × Nat) (links chunks : List (Word × Nat)) (n : Nat) (r : Nat → Word)
    (m : Memory) (b : Word) (heap : Memory) : Prop :=
  ArrayHolds p H P cells free rest links chunks n m b heap ∧ (∀ i < n, bucketWord heap b i = 0#64) ∧
    Since H [] ((r 2 - 4160#64, 4160) :: poolIdle P free rest links) (arrayCost n) m heap

/-- The function holds the memory. -/
private theorem arrayMemory (site : ArraySite p lib H P cells free rest links chunks cell n r m) :
    Leads p lib ⟨coreRV64AllocateBucketsBase, r, m⟩
      (Reached (coreRV64AllocateBucketsBase + 84#64)
        (ArrayReady p lib H P cells free rest links chunks cell n r m)) := by
  refine (arrayStart site).bind fun t hold => ?_
  obtain ⟨at_, frame, work, u15, pooled⟩ := hold
  obtain ⟨_, u, heap⟩ := t
  subst at_
  dsimp only at frame work u15 pooled
  have code' := frame.setting.code .allocateBuckets
  have u8 := work.1
  have value : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := toNat_small (by have := site.few; omega)
  rv_run code' 44 70
  rw [value]
  refine leads_branch (fun many => ?_) fun few => ?_
  · exact arrayLarge site frame work pooled (by omega)
  replace few : n ≤ 18 := by omega
  refine arrayFirst site frame work pooled few fun w frame work w9 => ?_
  refine arrayLook site few frame work w9 pooled (fun w out ready => arrayCut site few ready)
    fun w out frame work w9 idle => ?_
  obtain ⟨free', rest', idle⟩ := idle
  refine (arrayChunk site few frame work w9 idle).bind fun t hold => ?_
  obtain ⟨at_, frame, work, w9, b, held, first, last, new⟩ := hold
  obtain ⟨_, w, out⟩ := t
  subst at_
  refine (arrayLink site few frame work w9 held first last new).bind fun t hold => ?_
  obtain ⟨at_, ready⟩ := hold
  obtain ⟨_, w, out⟩ := t
  subst at_
  exact arrayCut site few ready

/-- A step that changes only the array and other memory. -/
private theorem ArrayHolds.after {z : Word × Nat} {d : Nat}
    (site : ArraySite p lib H P cells free rest links chunks cell n r m)
    (h : ArrayHolds p H P cells free rest links chunks n m b heap)
    (step : Since H [] [(b, 8 * n), z] d heap out) (mine : H.Owned m z.1 z.2)
    (off : ∀ f ∈ poolParts P links chunks, Apart z f) :
    ArrayHolds p H P cells free rest links chunks n m b out := by
  obtain ⟨own, taken, origin, place⟩ := h
  refine ⟨own, step.owned taken, origin, place.imp ?_ ?_⟩
  · rintro ⟨few, free', rest', links', chunks', pooled, spread⟩
    refine ⟨few, free', rest', links', chunks', pooled.through (F := []) step.plain (by simp) ?_,
      spread⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨.inl ⟨_, .head _, .refl⟩, .inr fun f mem =>
      (spread.apart mine (fun g mem => (off g mem).symm) f mem).symm⟩
  · rintro ⟨many, pooled, live, nonzero, new⟩
    refine ⟨many, pooled.through (F := []) step.plain (by simp) ?_,
      step.blocks _ _ (by omega) nonzero live (by simp), nonzero, new⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨.inr fun f mem => new.apart ?_, .inr off⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact site.pooled.taken
    · exact H.inside _ _ _ (site.pooled.blocks f mem).2.1

/-- A word of a cleared array is zero. -/
theorem zeros_bucket {i : Nat} (zeros : Zeros heap b (8 * n)) (lt : i < n) :
    bucketWord heap b i = 0#64 := by
  have zeros' : Zeros heap (b + BitVec.ofNat 64 (8 * i)) 8 := fun j less => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact zeros _ (by omega)
  exact read_zeros zeros' (BitVec.add_zero _).symm (BitVec.add_zero _).symm (by decide)

set_option maxRecDepth 65536 in
/-- The array after the call of `memset`. -/
private theorem arrayClear (site : ArraySite p lib H P cells free rest links chunks cell n r m)
    (ready : ArrayReady p lib H P cells free rest links chunks cell n r m u heap) :
    Leads p lib ⟨coreRV64AllocateBucketsBase + 84#64, u, heap⟩
      (Handed H ⟨coreRV64AllocateBucketsBase, r, m⟩
        ((r 2 - 4160#64, 4160) :: poolIdle P free rest links)
        fun q out => NewArray p H P cells free rest links chunks n r m (q 10) out) := by
  have link := site.link
  have taken := site.stackTaken
  have stack := site.stack
  have few := site.few
  obtain ⟨frame, ⟨u8, u18, u19⟩, b, u15, holds⟩ := ready
  obtain ⟨own, mine, origin, -⟩ := id holds
  obtain ⟨setting, u2, kept, saved, sg, since⟩ := id frame
  replace frame := fun _ : Unit => frame
  have gap : Apart (r 2 - 4160#64, 4160) (b, 8 * n) := by
    rcases origin with ⟨c, mem, part⟩ | new
    · exact ((site.pooled.idle mem).2.2 _ site.stackOff).mono_right part
    · exact (new.apart taken).symm
  obtain ⟨-, -, -, guard, guardFixed, keep, bytes, -⟩ := id setting.host
  have code' := setting.code .allocateBuckets
  have small : 8 * n < 2 ^ 64 := by omega
  rv_run code'
  rv_call (leads_clear (n := 8 * n) (be := 8) bytes) with q out changes answer
  rename_i still top
  obtain ⟨q10, zeros⟩ := answer
  have low : Part (r 2 - 64#64 - 4096#64, 4096) (r 2 - 4160#64, 4160) := by region
  have frame64 : Part (r 2 - 64#64, 64) (r 2 - 4160#64, 4160) := by region
  have writes : ∀ q ∈ [(b, 8 * n), (r 2 - 64#64 - 4096#64, 4096)], Span p.writable q.1 q.2 := by
    simpa using ⟨own.write, by region⟩
  have owned : ∀ q ∈ [(b, 8 * n), (r 2 - 64#64 - 4096#64, 4096)], H.Owned heap q.1 q.2 := by
    simpa using ⟨mine, taken_part (since.owned taken) low⟩
  have same : Frozen p heap out := changes_frozen changes writes
  have step := Since.changes changes owned
  have next : ArrayFrame p lib H cell (poolIdle P free rest links) (arrayCost n) r q m out := by
    refine (frame ()).after taken same step ?_ ?_ (by rv_fact) (by rv_keeps)
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨(gap.mono frame64).symm, by region⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨origin.imp (fun ⟨c, mem, part⟩ => ⟨c, .tail _ mem, part⟩) id,
        .inl ⟨_, .head _, low⟩⟩
  have result : NewArray p H P cells free rest links chunks n r m b out :=
    ⟨holds.after site step (taken_part taken low) fun f mem => (site.stackOff f mem).mono low,
      fun i lt => zeros_bucket zeros lt, next.since⟩
  replace result := fun _ : Unit => result
  obtain ⟨setting, q2, kept, saved, sg, since⟩ := next
  simp only [SavedAt, and_true] at saved
  obtain ⟨s1, s8, s9, s18, s19⟩ := saved
  have code' := setting.code .allocateBuckets
  have q18 : q 18 = cell := by rv_fact
  clear changes step
  rv_run code'
  rv_run code'
  refine handed_back link (by rv_fact) (by rv_fact) (by rv_keeps) (result ()).2.2.keeps ?_
  rw [show Btcd.RiscV.put _ _ _ 10 = b by rv_fact]
  exact result ()

/-- `_M_allocate_buckets` for `n` buckets. -/
theorem leads_allocateBuckets
    (site : ArraySite p lib H P cells free rest links chunks cell n r m) :
    Leads p lib ⟨coreRV64AllocateBucketsBase, r, m⟩ (Handed H ⟨coreRV64AllocateBucketsBase, r, m⟩
      ((r 2 - 4160#64, 4160) :: poolIdle P free rest links)
      fun q out => NewArray p H P cells free rest links chunks n r m (q 10) out) := by
  refine (arrayMemory site).bind fun t hold => ?_
  obtain ⟨at_, ready⟩ := hold
  obtain ⟨_, w, out⟩ := t
  subst at_
  exact arrayClear site ready

end BtcLean.Impl.ISA.RV64.Chain

import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.RowAt
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateBuckets.Chunk
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateBuckets.Look
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateBuckets.Parts

/-!
# A new bucket array of a coin cache on x86-64

`_M_allocate_buckets` gets the memory of the array from the pool or from `operator new` and
clears it.

Checked claims:

* `leads_allocateBuckets`: the function returns an array of empty buckets that was not in use. The
  rest of the pool keeps its description, and the cells in use keep their bytes.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ArrayHolds PoolAt Since arrayCost bucketWord one_frozen
  changes_frozen one_since poolIdle poolParts shift_three taken_part zeros_bucket)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P b fs : Word}
  {cells free : List (Word × Nat)} {rest : Word × Nat} {links chunks : List (Word × Nat)}
  {n : Nat} {r u : Nat → Word} {f g : Flags} {m heap : Memory}

/-- What the function returns. -/
def NewArray (p : Permissions) (H : Heap (UserData p)) (P : Word)
    (cells free : List (Word × Nat)) (rest : Word × Nat) (links chunks : List (Word × Nat))
    (n : Nat) (r : Nat → Word) (m : Memory) (b : Word) (heap : Memory) : Prop :=
  ArrayHolds (user p) H P cells free rest links chunks n m b heap ∧
    (∀ i < n, bucketWord heap b i = 0#64) ∧
    Since H [] ((r 4 - 4152#64, 4152) :: poolIdle P free rest links) (arrayCost n) m heap

/-- The function holds the memory. -/
private theorem arrayMemory (site : ArraySite p lib H P cells free rest links chunks fs n r m) :
    Leads p lib ⟨coreAMD64AllocateBucketsBase, r, f, m, fs⟩
      (Reached (coreAMD64AllocateBucketsBase + 85#64) fs fun w out =>
        ∃ b, ArrayReady p lib H P fs cells free rest links chunks n b r w m out) := by
  refine (arrayStart site).bind fun t hold => ?_
  obtain ⟨_, u, g, heap, seg⟩ := t
  obtain ⟨at_, tls, frame, pooled⟩ := hold
  dsimp only at at_ tls frame pooled
  subst at_
  obtain rfl := tls.symm
  have code' := frame.setting.code .allocateBuckets
  have u3 := frame.u3
  have few := site.few
  have value : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  x_run code' 52 192
  rw [value]
  refine leads_branch (fun many => ?_) fun few' => ?_
  · exact arrayLarge site frame pooled (by omega)
  replace few' : n ≤ 18 := by omega
  refine arrayFirst site frame pooled few' (fun w g frame w0 => ?_)
    fun w g out b ready => reached ⟨b, ready⟩
  refine arrayLook site few' frame w0 pooled (fun w g out ready => arrayCut site few' ready)
    fun w g out frame w5 idle => ?_
  obtain ⟨free', rest', idle⟩ := idle
  refine (arrayChunk site few' frame w5 idle).bind fun t hold => ?_
  obtain ⟨_, w, g, out, seg⟩ := t
  obtain ⟨at_, tls, frame, w5, w7, b, held, first, last, new⟩ := hold
  dsimp only at at_ tls frame w5 w7 held first last new
  subst at_
  obtain rfl := tls.symm
  refine (arrayLink site few' frame w5 w7 held first last new).bind fun t hold => ?_
  obtain ⟨_, w, g, out, seg⟩ := t
  obtain ⟨at_, tls, ready⟩ := hold
  dsimp only at at_ tls ready
  subst at_
  obtain rfl := tls.symm
  exact arrayCut site few' ready

set_option maxRecDepth 65536 in
/-- The array after the call of `memset`. -/
private theorem arrayClear (site : ArraySite p lib H P cells free rest links chunks fs n r m)
    (ready : ArrayReady p lib H P fs cells free rest links chunks n b r u m heap) :
    Leads p lib ⟨coreAMD64AllocateBucketsBase + 85#64, u, g, heap, fs⟩
      (Handed H ⟨coreAMD64AllocateBucketsBase, r, f, m, fs⟩
        ((r 4 - 4152#64, 4152) :: poolIdle P free rest links)
        fun q out => NewArray p H P cells free rest links chunks n r m (q 0) out) := by
  have link := site.link
  have taken := site.stackTaken
  have stack := site.stack
  have shownTop := site.top
  have few := site.few
  obtain ⟨⟨setting, u12, u3, u4, kept, df, back, s12, s5, s3, sg, since⟩, u1, holds⟩ := ready
  obtain ⟨own, mine, origin, -⟩ := id holds
  have gap : Apart (r 4 - 4152#64, 4160) (b, 8 * n) := by
    rcases origin with ⟨c, mem, part⟩ | new
    · exact ((site.pooled.idle mem).2.2 _ site.stackOff).mono_right part
    · exact (new.apart taken).symm
  have guardFixed := setting.host.guardFixed
  have guard := setting.host.guard
  have keep := setting.host.keep
  have bytes := setting.host.bytes
  have code' := setting.code .allocateBuckets
  have small : 8 * n < 2 ^ 64 := by omega
  have before : ArrayFrame p lib H P fs n (poolIdle P free rest links) (arrayCost n) r u m heap :=
    ⟨setting, u12, u3, u4, kept, df, back, s12, s5, s3, sg, since⟩
  x_run code' 98
  x_call (leads_clear (n := 8 * n) (be := 8) bytes) with q out changes ⟨q0, zeros⟩
  rename_i kept1 forward top
  replace top : q 4 = r 4 - 40#64 := by rw [top]; bv_omega
  rw [show r 4 + 18446744073709547472#64 = r 4 - 4144#64 by bv_omega] at changes
  have push : Changes [(r 4 - 48#64, 8)] heap
      (storeLE 8 heap (r 4 + 18446744073709551568#64) 6956626#64) := by region
  have all : Changes [(r 4 - 48#64, 8), (b, 8 * n), (r 4 - 4144#64, 4096)] heap out :=
    (push.mono (by simp)).trans (changes.mono (by simp))
  have low : Part (r 4 - 4144#64, 4096) (r 4 - 4152#64, 4152) := by region
  have slot : Part (r 4 - 48#64, 8) (r 4 - 4152#64, 4152) := by region
  have wide : Part (r 4 - 4152#64, 4152) (r 4 - 4152#64, 4160) := by region
  have owned : ∀ q ∈ [(r 4 - 48#64, 8), (b, 8 * n), (r 4 - 4144#64, 4096)],
      H.Owned heap q.1 q.2 := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨since.owned (taken_part taken (slot.trans wide)), mine,
      since.owned (taken_part taken (low.trans wide))⟩
  have writable : ∀ q ∈ [(r 4 - 48#64, 8), (b, 8 * n), (r 4 - 4144#64, 4096)],
      RV64.Span (writes p) q.1 q.2 := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, own.write, by region⟩
  have same := changes_frozen (p := user p) all writable
  have step := Since.changes (H := H) all owned
  have frame48 : Part (r 4 - 40#64, 48) (r 4 - 4152#64, 4160) := by region
  have after := before.after taken same step (w := q) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, (gap.mono frame48).symm, by region⟩) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨.inl ⟨_, .head _, slot⟩,
      origin.imp (fun ⟨c, mem, part⟩ => ⟨c, .tail _ mem, part⟩) id, .inl ⟨_, .head _, low⟩⟩)
    (by x_keeps) forward
  have result : NewArray p H P cells free rest links chunks n r m b out := by
    refine ⟨holds.through site.pooled step ?_, fun i lt => zeros_bucket zeros lt,
      after.since.less (by omega)⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨.inr (.inr ⟨taken_part taken (slot.trans wide), fun f mem =>
      (site.stackOff f mem).mono (slot.trans wide)⟩), .inl .refl,
      .inr (.inr ⟨taken_part taken (low.trans wide), fun f mem =>
        (site.stackOff f mem).mono (low.trans wide)⟩)⟩
  obtain ⟨setting', u12', u3', u4', kept', df', back', s12', s5', s3', sg', since'⟩ := after
  have code' := setting'.code .allocateBuckets
  clear changes all push
  x_run code' 98
  x_run code' 200
  refine handed_back rfl (by x_fact) (by x_keeps) (by x_fact) result.2.2.keeps ?_
  convert result using 1
  x_fact

/-- `_M_allocate_buckets` for `n` buckets. -/
theorem leads_allocateBuckets
    (site : ArraySite p lib H P cells free rest links chunks fs n r m) :
    Leads p lib ⟨coreAMD64AllocateBucketsBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64AllocateBucketsBase, r, f, m, fs⟩
        ((r 4 - 4152#64, 4152) :: poolIdle P free rest links)
        fun q out => NewArray p H P cells free rest links chunks n r m (q 0) out) := by
  refine (arrayMemory site).bind fun t hold => ?_
  obtain ⟨_, u, g, heap, seg⟩ := t
  obtain ⟨at_, tls, b, ready⟩ := hold
  dsimp only at at_ tls ready
  subst at_
  obtain rfl := tls.symm
  exact arrayClear site ready

end BtcLean.Impl.ISA.X86.Chain

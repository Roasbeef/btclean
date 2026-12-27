import BtcLean.Impl.ISA.X86.Chain.MerkleGrow.MerkleMoving
import BtcLean.Impl.ISA.X86.Chain.MerklePad

/-!
  # A full vector in Core's merkle computation on x86-64

  If the vector of an odd level is full, it moves to a block of twice the size before it takes
  the last hash again. The code stores the new hash, copies the old ones and returns the old
  block.

  Checked claims:
  * `leads_grow`: the vector then leads to the new block with the longer level.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean BtcLean.Merkle BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Level Full Grown Appended appended offsets_ne owned_slice
  shown_slice part_slice
  foldLevel_odd words_same changes_parts copy_append copy_keep copy_trans slice_apart outside_part
  changes_copy copy_slice keeps_copy taken_part add_sub_cancel_word row_ends)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs v b c d : Word}
  {n cap k : Nat} {m start heap : Memory} {r u w : Nat → Word} {g : Flags} {xs : List Hash256}
  {f : Bool}

/-- The arguments of the function that appends to a full vector on RV64. Here the same code is
inline. It uses the stack below the frame of the function. -/
def growView (r : Nat → Word) (v c : Word) (k : Nat) : Nat → Word
  | 2 => r 4 - 72#64
  | 10 => v
  | 11 => c + BitVec.ofNat 64 (32 * k)
  | 12 => c + BitVec.ofNat 64 (32 * (k - 1))
  | _ => 0#64

/-- The duties for growing the vector. -/
theorem growSite (site : MerkleSite p H v b n cap r m) (some : 1 < xs.length)
    (odd : xs.length % 2 = 1)
    (level : Level (user p) H v b n cap (callView r) m c xs.length xs heap) :
    Full (user p) H v c xs.length xs.length (growView r v c xs.length) heap := by
  have stack := site.stack
  refine level.site site.view odd some rfl ?_ ?_ rfl rfl rfl
  · change Owned (reads p) (writes p) 16 (r 4 - 72#64 - 4208#64, 4208)
    region
  · rw [view_stack]
    change Part (r 4 - 72#64 - 4208#64, 4208) _
    region

/-- A range that was in use stays in use during the move. -/
theorem grown_owned {q : Nat → Word} {e : Word} {j : Nat} (grown : Grown H d k q heap start)
    (own : H.Owned heap e j) (gap : Apart (q 2 - 4208#64, 4208) (e, j)) : H.Owned start e j :=
  fun i lt => (grown.keeps _ (own i lt) (outside_iff.mpr fun _ mem hit =>
    gap _ (List.mem_singleton.mp mem ▸ hit) (hits_offset lt))).2

set_option maxRecDepth 65536 in
/-- One round of the loop that copies the old hashes. -/
theorem growStep {i : Nat} (host : Host p lib fs) (site : MerkleSite p H v b n cap r m)
    (full : Full (user p) H v c k k (growView r v c k) heap)
    (grown : Grown H d k (growView r v c k) heap start)
    (taken : H.Owned heap (r 4 - 4312#64) 4320) (lt : i < k) {mid : Memory}
    (now : MerkleMoving p fs v c d k r w m start i u mid) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase + 592#64, u, g, mid, fs⟩ fun t =>
      t.pc = (if i + 1 = k then coreAMD64ComputeMerkleRootBase + 622#64
        else coreAMD64ComputeMerkleRootBase + 592#64) ∧ t.fsBase = fs ∧
      MerkleMoving p fs v c d k r w m start (i + 1) t.regs t.mem := by
  obtain ⟨saved, old, copied, last, end_, u0, u1, u6, u8, u10, u13, kept, df⟩ := now
  have ⟨guard, guardFixed, _, _, _⟩ := host
  have stack := site.stack
  obtain ⟨a, from_⟩ : ∃ a, c + BitVec.ofNat 64 (32 * i) = a := ⟨_, rfl⟩
  obtain ⟨e, to_⟩ : ∃ e, d + BitVec.ofNat 64 (32 * i) = e := ⟨_, rfl⟩
  have wrap := grown.wrap
  have mine : Owned (user p).readable (user p).writable 16 (d, 64 * k) := grown.own
  have ours : Owned (user p).readable (user p).writable 16 (c, 32 * k) := full.block
  have src : Shown (reads p) 1 (a, 32) := from_ ▸ shown_slice ours.toShown (by omega)
  have dst : Owned (reads p) (writes p) 1 (e, 32) := to_ ▸ owned_slice mine (by omega)
  have inC : Part (a, 32) (c, 32 * k) := from_ ▸ part_slice (by omega)
  have inD : Part (e, 32) (d, 64 * k) := to_ ▸ part_slice (by omega)
  have offStack : Apart (e, 32) (r 4 - 4312#64, 4320) := (grown.apart taken).mono inD
  have offVector : Apart (e, 32) (v, 24) := (grown.apart full.vectorTaken).mono inD
  have offBlock : Apart (d, 64 * k) (c, 32 * k) := grown.apart (Heap.block_owned full.live)
  have offBoth : Apart (e, 32) (a, 32) := (offBlock.mono inD).mono_right inC
  have offLast : Apart (e, 32) (d + BitVec.ofNat 64 (32 * k), 32) :=
    to_ ▸ (slice_apart (by omega) (by omega)).symm
  have offDone : Apart (e, 32) (d, 32 * i) := by
    simpa [to_] using slice_apart (a := d) (o := 0) (k := 32 * i) (q := 32 * i) (j := 32)
      (by omega) (by omega)
  rw [from_] at u6
  rw [to_] at u1
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .computeMerkleRoot
  x_run code' 592 622
  refine leads_pause (known := fun out => Changes [(e, 32)] mid out ∧ Copy mid out e a 32 ∧
    InsertSaved p fs r m out ∧ readLE out (v + 16#64) 8 = c + BitVec.ofNat 64 (32 * k))
    ⟨by region, ?_, ?_, by x_fact⟩ ?_
  · refine fun i lt => words_same ?_ ?_ ?_ ?_ i lt
    all_goals x_fact
  · constructor <;> x_fact
  clear code' code back s15 s14 s13 s12 s5 s3 sg end_
  rintro out ⟨stores, both, saved, end_⟩
  have same : Copy start mid a a 32 := changes_copy old (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨offBlock.mono_right inC, full.two.mono_right inC⟩)
  have old : Changes [(d, 64 * k), (r 4 - 72#64 - 4208#64, 4208)] start out :=
    old.trans (changes_parts stores (by simpa using .inl inD))
  have copied : Copy start out d c (32 * (i + 1)) := by
    refine copy_append (copy_keep copied stores (by simpa using offDone)) ?_
    change Copy start out (d + BitVec.ofNat 64 (32 * i)) (c + BitVec.ofNat 64 (32 * i)) 32
    rw [from_, to_]
    exact copy_trans both same
  have last := copy_keep last stores (by simpa using offLast)
  clear both same stores
  have step (x : Word) : x + BitVec.ofNat 64 (32 * (i + 1)) = x + BitVec.ofNat 64 (32 * i) +
      32#64 := by rw [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
  have now (z1 z2 z3 z4 : Word) : MerkleMoving p fs v c d k r w m start (i + 1)
      (put (put (put (put (put (put u 21 z4) 20 z3) 19 z2) 18 z1) 6 (a + 32#64)) 1 (e + 32#64))
      out := by
    refine ⟨saved, old, copied, last, end_, by x_fact, ?_, ?_, by x_fact, by x_fact, by x_fact,
      by x_keeps, by x_fact⟩
    · rw [step, to_]
      x_fact
    · rw [step, from_]
      x_fact
  refine leads_branch (fun yes => ?_) fun no => ?_
  · rw [← to_, ← step] at yes
    refine .done ⟨?_, rfl, now _ _ _ _⟩
    by_cases end_ : i + 1 = k
    · rw [ite_eq_left end_]
      rfl
    · exact absurd yes.symm (offsets_ne (by omega) (by omega))
  · refine .done ⟨?_, rfl, now _ _ _ _⟩
    rw [ite_eq_right fun end_ => no (by rw [← to_, ← step, end_])]
    rfl

/-- The loop that copies the old hashes. -/
theorem growLoop {i j : Nat} (host : Host p lib fs) (site : MerkleSite p H v b n cap r m)
    (full : Full (user p) H v c k k (growView r v c k) heap)
    (grown : Grown H d k (growView r v c k) heap start)
    (taken : H.Owned heap (r 4 - 4312#64) 4320) (more : i + (j + 1) = k) {mid : Memory}
    (now : MerkleMoving p fs v c d k r w m start i u mid) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase + 592#64, u, g, mid, fs⟩
      (Reached (coreAMD64ComputeMerkleRootBase + 622#64) fs
        (MerkleMoving p fs v c d k r w m start k)) := by
  induction j generalizing i u g mid with
  | zero =>
    refine (growStep host site full grown taken (by omega) now).mono fun t done => ?_
    rwa [ite_eq_left more, more] at done
  | succ j ih =>
    refine (growStep host site full grown taken (by omega) now).bind fun t done => ?_
    rw [ite_eq_right (by omega)] at done
    obtain ⟨pc, u, g, heap, seg⟩ := t
    obtain ⟨same, tls, now⟩ := done
    dsimp only at same tls now
    subst same tls
    exact ih (by omega) now

set_option maxRecDepth 65536 in
/-- The request for the new block. -/
theorem growAsk (host : Host p lib fs) (site : MerkleSite p H v b n cap r m)
    (heaps : lib.Covers (heapLibrary (native H))) (saved : InsertSaved p fs r m heap)
    (full : Full (user p) H v c k k (growView r v c k) heap)
    (taken : H.Owned heap (r 4 - 4312#64) 4320) (regs : MerkleRegs v f r u) (u8 : u 8 = c)
    (u9 : u 9 = BitVec.ofNat 64 (32 * k)) (u11 : u 11 = BitVec.ofNat 64 k)
    (u13 : u 13 = c + BitVec.ofNat 64 (32 * k)) (room : ∃ j, H.room heap (j + units (64 * k))) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase + 448#64, u, g, heap, fs⟩
      (Reached (coreAMD64ComputeMerkleRootBase + 592#64) fs fun q out => ∃ d start,
        Grown H d k (growView r v c k) heap start ∧
        MerkleMoving p fs v c d k r u m start 0 q out) := by
  obtain ⟨u4, u5, u12, u14, u15, df⟩ := regs
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := site.stack
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .computeMerkleRoot
  have small := full.small
  unfold largeLimit at small
  x_run code' 528
  refine leads_branch (fun yes => ?_) fun _ => ?_
  · have := congrArg BitVec.toNat yes
    rw [toNat_small (by omega), toNat_small (by omega)] at this
    omega
  obtain ⟨sum, more, _, bytes⟩ := RV64.Chain.double full.small
  x_run code' 528
  rw [sum]
  refine leads_branch (fun yes => absurd yes more) fun _ => ?_
  x_run code' 528
  have few : (if 288230376151711743 < (BitVec.ofNat 64 (2 * k)).toNat then 288230376151711743#64
      else BitVec.ofNat 64 (2 * k)) = BitVec.ofNat 64 (2 * k) :=
    ite_eq_right (by rw [toNat_small (by omega)]; omega)
  simp only [few, bytes] at code' code ⊢
  x_run code'
  refine leads_pause (known := fun mid =>
    Changes [(r 4 - 72#64 - 4208#64, 4208)] heap mid ∧ InsertSaved p fs r m mid ∧
    readLE mid (r 4 - 112#64) 8 = 8515525#64 ∧ readLE mid (r 4 - 80#64) 8 = c ∧
    readLE mid (r 4 - 88#64) 8 = BitVec.ofNat 64 (32 * k) ∧
    readLE mid (r 4 - 96#64) 8 = BitVec.ofNat 64 (64 * k)) ⟨by region, ?_, ?_⟩ ?_
  · constructor <;> x_fact
  · exact ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩
  clear code' code back s15 s14 s13 s12 s5 s3 sg
  rintro mid ⟨old, saved, ret, at8, at9, at10⟩
  obtain ⟨sameTaken, _, sameRoom⟩ := Heap.same (H := H) old
    (List.forall_mem_singleton.mpr full.stackTaken)
  have some := full.some
  x_heap (leads_new (H := H) (n := 64 * k) heaps
    (link := by
      simp only [↓readPut]
      rw [show r 4 + 18446744073709551504#64 = r 4 - 112#64 by x_fact, ret, Wide.Canonical]
      decide)
    (small := full.small) (some := by omega) (room := by rwa [sameRoom]))
    with q start same keeps grant
  obtain ⟨d, q0⟩ : ∃ d, q 0 = d := ⟨_, rfl⟩
  rw [q0] at grant
  have grown : Grown H d k (growView r v c k) heap start :=
    .granted (a := r 4 - 4208#64) full old (by
      rwa [show r 4 + 18446744073709547408#64 = r 4 - 4208#64 by x_fact] at grant) (by
        change Part _ (r 4 - 72#64 - 4208#64, 4208)
        region)
  have wrap := grown.wrap
  have mine : Owned (user p).readable (user p).writable 16 (d, 64 * k) := grown.own
  have ours : Owned (user p).readable (user p).writable 16 (c, 32 * k) := full.block
  obtain ⟨a, from_⟩ : ∃ a, c + BitVec.ofNat 64 (32 * (k - 1)) = a := ⟨_, rfl⟩
  obtain ⟨e, to_⟩ : ∃ e, d + BitVec.ofNat 64 (32 * k) = e := ⟨_, rfl⟩
  have next : c + BitVec.ofNat 64 (32 * k) = a + 32#64 := by
    rw [← from_, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have src : Shown (reads p) 1 (a, 32) := from_ ▸ shown_slice ours.toShown (by omega)
  have dst : Owned (reads p) (writes p) 1 (e, 32) := to_ ▸ owned_slice mine (by omega)
  have inC : Part (a, 32) (c, 32 * k) := from_ ▸ part_slice (by omega)
  have inD : Part (e, 32) (d, 64 * k) := to_ ▸ part_slice (by omega)
  have offStack : Apart (e, 32) (r 4 - 4312#64, 4320) := (grown.apart taken).mono inD
  have offVector : Apart (e, 32) (v, 24) := (grown.apart full.vectorTaken).mono inD
  have offBoth : Apart (e, 32) (a, 32) :=
    ((grown.apart (Heap.block_owned full.live)).mono inD).mono_right inC
  have spills : Copy mid start (r 4 - 96#64) (r 4 - 96#64) 104 :=
    keeps_copy keeps (fun i lt => sameTaken ▸ taken_part taken (by region) i lt)
      (by simpa using by region)
  have object : Copy heap start v v 24 := keeps_copy grown.keeps full.vectorTaken
    (List.forall_mem_singleton.mpr full.one)
  have end_ : readLE start (v + 16#64) 8 = c + BitVec.ofNat 64 (32 * k) := by
    rw [← full.full]
    x_fact
  replace at8 : readLE start (r 4 - 80#64) 8 = c := by x_fact
  replace at9 : readLE start (r 4 - 88#64) 8 = BitVec.ofNat 64 (32 * k) := by x_fact
  replace at10 : readLE start (r 4 - 96#64) 8 = BitVec.ofNat 64 (64 * k) := by x_fact
  replace saved := saved.copied host same (by
    have := copy_slice spills (o := 32) (k := 72) (by decide)
    rwa [show r 4 - 96#64 + BitVec.ofNat 64 32 = r 4 - 64#64 by bv_omega] at this)
  rw [next] at u13
  clear ret old keeps spills object sameTaken sameRoom
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .computeMerkleRoot
  -- The code adds the size of the old block to the address of the new one.
  have to0 : d + (BitVec.ofNat 64 (32 * k) + 8#64) = e + 8#64 := by rw [← to_, BitVec.add_assoc]
  have to1 : d + (BitVec.ofNat 64 (32 * k) + 16#64) = e + 16#64 := by
    rw [← to_, BitVec.add_assoc]
  have to2 : d + (BitVec.ofNat 64 (32 * k) + 24#64) = e + 24#64 := by
    rw [← to_, BitVec.add_assoc]
  have dst0 : Owned (reads p) (writes p) 1 (d + BitVec.ofNat 64 (32 * k), 16) := by
    rw [to_]
    region
  have dst1 : Owned (reads p) (writes p) 1 (d + (BitVec.ofNat 64 (32 * k) + 16#64), 16) := by
    rw [to1]
    region
  have off0 : Apart (d + BitVec.ofNat 64 (32 * k), 16) (a, 32) := by
    rw [to_]
    region
  x_run code' 592
  simp only [to_, to0, to1, to2] at code ⊢
  refine leads_pause (known := fun out => Changes [(e, 32)] start out ∧ Copy start out e a 32 ∧
    InsertSaved p fs r m out ∧ readLE out (v + 16#64) 8 = c + BitVec.ofNat 64 (32 * k))
    ⟨by region, ?_, ?_, by x_fact⟩ ?_
  · refine fun i lt => words_same ?_ ?_ ?_ ?_ i lt
    all_goals x_fact
  · constructor <;> x_fact
  clear code' code back s15 s14 s13 s12 s5 s3 sg end_
  rintro out ⟨stores, last, saved, end_⟩
  refine leads_branch (fun yes => absurd (yes.trans next.symm) (row_ends some (by omega)))
    fun _ => ?_
  have code' := saved.code .computeMerkleRoot
  x_run code' 592
  rw [← next, add_sub_cancel_word, BitVec.add_comm _ d]
  refine reached ⟨d, start, grown, saved, changes_parts stores (by simpa using .inl inD),
    fun i lt => absurd lt (Nat.not_lt_zero _), by rw [to_, from_]; exact last, end_, by x_fact,
    ?_, ?_, by x_fact, by x_fact, by x_fact, ?_, by x_fact⟩
  · rw [Nat.mul_zero, BitVec.add_zero]
    x_fact
  · rw [Nat.mul_zero, BitVec.add_zero]
    x_fact
  · replace u4 : u 4 = r 4 + 18446744073709551512#64 := u4.trans (by bv_omega)
    x_keeps

set_option maxRecDepth 65536 in
/-- The function returns the old block and stores the fields of the vector. -/
theorem growEnd (host : Host p lib fs) (site : MerkleSite p H v b n cap r m)
    (heaps : lib.Covers (heapLibrary (native H)))
    (full : Full (user p) H v c k k (growView r v c k) heap)
    (grown : Grown H d k (growView r v c k) heap start) (w4 : w 4 = r 4 - 104#64)
    (w14 : w 14 = v) (taken : H.Owned heap (r 4 - 4312#64) 4320)
    (offStack : Apart (r 4 - 4312#64, 4320) (c, 32 * k)) {mid : Memory}
    (now : MerkleMoving p fs v c d k r w m start k u mid) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase + 622#64, u, g, mid, fs⟩
      (Reached (coreAMD64ComputeMerkleRootBase + 112#64) fs fun q fin =>
        InsertSaved p fs r m fin ∧
        H.Keeps [(v, 24), (c, 32 * k), (r 4 - 72#64 - 4208#64, 4208)] heap fin ∧
        Appended H v c d k (growView r v c k) heap fin ∧ q 0 = d ∧
        q 2 = d + BitVec.ofNat 64 (32 * (k + 1)) ∧ Keeps [3, 4, 5, 12, 14, 15] q w ∧
        Forward q) := by
  obtain ⟨saved, old, copied, last, end_, u0, u1, u6, u8, u10, u13, kept, df⟩ := now
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := site.stack
  have ne : c ≠ 0#64 := full.nonzero
  have vector := site.vector
  have gap := site.one
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .computeMerkleRoot
  x_run code' 627
  refine leads_branch (fun yes => absurd yes ne) fun _ => ?_
  x_run code'
  have after : d + (BitVec.ofNat 64 (32 * k) + 32#64) = d + BitVec.ofNat 64 (32 * (k + 1)) := by
    rw [Nat.mul_succ, BitVec.ofNat_add]
  rw [after] at code
  rw [after, add_sub_cancel_word]
  refine leads_pause (known := fun out => Changes [(r 4 - 72#64 - 4208#64, 4208)] mid out ∧
    InsertSaved p fs r m out ∧ readLE out (r 4 - 112#64) 8 = 8515653#64 ∧
    readLE out (r 4 - 80#64) 8 = d ∧
    readLE out (r 4 - 88#64) 8 = d + BitVec.ofNat 64 (32 * (k + 1)) ∧
    readLE out (r 4 - 96#64) 8 = BitVec.ofNat 64 (64 * k)) ⟨by region, ?_, ?_⟩ ?_
  · constructor <;> x_fact
  · refine ⟨by x_fact, by x_fact, ?_, by x_fact⟩
    rw [← after]
    x_fact
  clear code' code back s15 s14 s13 s12 s5 s3 sg
  rintro out ⟨stores, saved, ret, at0, at2, at10⟩
  have pushed : Changes [(d, 64 * k), (r 4 - 72#64 - 4208#64, 4208)] start out :=
    old.trans (stores.mono (by simp))
  have copied : Copy start out d c (32 * k) := copy_keep copied stores (by
    simpa using (grown.apart (taken_part taken (by region :
      Part (r 4 - 72#64 - 4208#64, 4208) (r 4 - 4312#64, 4320)))).symm.mono_right
        (.head (by omega)))
  have last := copy_keep last stores (by
    simpa using (grown.apart (taken_part taken (by region :
      Part (r 4 - 72#64 - 4208#64, 4208) (r 4 - 4312#64, 4320)))).symm.mono_right
        (part_slice (by have := full.some; omega)))
  have live : H.block out c (32 * k) := (grown.changes pushed).blocks c _ full.live
  clear old stores end_
  have below := full.wrap
  x_heap (leads_delete (H := H) (n := 32 * k) heaps
    (link := by
      simp only [↓readPut]
      rw [show r 4 + 18446744073709551504#64 = r 4 - 112#64 by x_fact, ret, Wide.Canonical]
      decide)
    (small := by omega) (block := live)) with q done same keeps release
  rw [show r 4 + 18446744073709547408#64 = r 4 - 4208#64 by x_fact] at release keeps
  have inner : Part (r 4 - 4208#64, 4096) (r 4 - 72#64 - 4208#64, 4208) := by region
  have now := grown.changes pushed
  have spills : Copy out done (r 4 - 96#64) (r 4 - 96#64) 24 := by
    refine keeps_copy keeps (taken_part now.stack (by
      change Part _ (r 4 - 72#64 - 4208#64, 4208)
      region)) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(offStack.mono (by region)).symm, by region⟩
  have frame : Copy out done (r 4 - 64#64) (r 4 - 64#64) 72 := by
    refine keeps_copy keeps (grown_owned now (taken_part taken (by region)) (by
      change Apart (r 4 - 72#64 - 4208#64, 4208) _
      region)) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(offStack.mono (by region)).symm, by region⟩
  replace at0 : readLE done (r 4 - 80#64) 8 = d := by x_fact
  replace at2 : readLE done (r 4 - 88#64) 8 = d + BitVec.ofNat 64 (32 * (k + 1)) := by x_fact
  replace at10 : readLE done (r 4 - 96#64) 8 = BitVec.ofNat 64 (64 * k) := by x_fact
  have saved := saved.copied host same frame
  clear ret keeps spills frame
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .computeMerkleRoot
  x_run code' 112
  refine leads_pause (known := fun fin => Changes [(v, 24)] done fin ∧
    InsertSaved p fs r m fin ∧ readLE fin v 8 = d ∧
    readLE fin (v + 8#64) 8 = d + BitVec.ofNat 64 (32 * (k + 1)) ∧
    readLE fin (v + 16#64) 8 = d + BitVec.ofNat 64 (64 * k)) ⟨by region, ?_, ?_⟩ ?_
  · constructor <;> x_fact
  · exact ⟨by x_fact, by x_fact, by x_fact⟩
  clear code' code back s15 s14 s13 s12 s5 s3 sg
  rintro fin ⟨stores, saved, first', last', full'⟩
  obtain ⟨all, done⟩ := appended full grown pushed copied last release inner stores first' last'
    full'
  have w4' : w 4 = r 4 + 18446744073709551512#64 := w4.trans (by bv_omega)
  clear w4
  exact reached ⟨saved, all, done, by x_fact, by x_fact, by x_keeps, by x_fact⟩

/-- An odd level gets its last hash twice. The vector is full and moves to a larger block. -/
theorem leads_grow (host : Host p lib fs) (site : MerkleSite p H v b n cap r m)
    (heaps : lib.Covers (heapLibrary (native H))) (room : ∃ j, H.room m (j + units (64 * n)))
    (some : 1 < xs.length) (odd : xs.length % 2 = 1)
    (stage : MerkleStage p H fs v b n cap r m c xs.length xs f u heap) (u3 : u 3 = 1#64)
    (u8 : u 8 = c) (u9 : u 9 = BitVec.ofNat 64 (32 * xs.length))
    (u11 : u 11 = BitVec.ofNat 64 xs.length)
    (u13 : u 13 = c + BitVec.ofNat 64 (32 * xs.length)) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase + 448#64, u, g, heap, fs⟩
      (Reached (coreAMD64ComputeMerkleRootBase + 112#64) fs
        (MerklePadded p H fs v b n cap r m xs f)) := by
  obtain ⟨saved, level, regs⟩ := stage
  have full := growSite site some odd level
  have taken : H.Owned heap (r 4 - 4312#64) 4320 := view_stack ▸ level.stack
  have offStack : Apart (r 4 - 4312#64, 4320) (c, 32 * xs.length) :=
    (level.apart site.stackTaken site.two.symm).symm
  have rooms : ∃ j, H.room heap (j + units (64 * xs.length)) := by
    obtain less | ⟨now, _, same⟩ := level.spare odd
    · omega
    · rw [now]
      exact room.imp fun j => same _
  refine from_there (growAsk host site heaps saved full taken regs u8 u9 u11 u13 rooms)
    fun q g out ⟨d, start, grown, moving⟩ => ?_
  obtain ⟨u4, u5, u12, u14, u15, df⟩ := regs
  refine from_there (growLoop (j := xs.length - 1) host site full grown taken (by omega) moving)
    fun q g out moving => ?_
  refine from_there (growEnd host site heaps full grown u4 u14 taken offStack moving)
    fun q g fin ⟨saved, keeps, done, q0, q2, kept, forward⟩ => ?_
  have twice : foldLevel (xs ++ [xs[xs.length - 1]]) = foldLevel xs := by
    have := foldLevel_odd odd (List.ne_nil_of_length_pos (by omega))
    rwa [List.getLast_eq_getElem] at this
  have stack := site.stack
  have next := level.grow odd some (Nat.lt_irrefl _) done keeps rfl (by
    rw [view_stack]
    region) rfl site.view (by rw [view_stack]; exact offStack.symm)
  have count : (xs ++ [xs[xs.length - 1]]).length = xs.length + 1 := by simp
  refine reached ⟨by x_fact, d, _, _, ⟨saved, next, ?_⟩, q0, by rw [count]; exact q2, by omega,
    by omega, by omega, twice⟩
  constructor <;> x_fact

end BtcLean.Impl.ISA.X86.Chain

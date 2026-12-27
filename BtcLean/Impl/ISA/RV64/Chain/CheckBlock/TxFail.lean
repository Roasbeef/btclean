import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Transactions
import BtcLean.Impl.ISA.RV64.Chain.MessageLibrary
import BtcLean.Impl.ISA.RV64.Chain.StringCopy

/-!
  # The rejection of a block with a bad transaction in CheckBlock of Core on RV64

  The function copies the reason of the transaction and prints its hash and its message
  into a new message. Six strings exist at the end.

  Checked claims:
  * `txFailed`: the rejection records the code `BLOCK_CONSENSUS` in the state and comes to
    the common end with the result false.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m1 m heap : Memory}
  {w : Nat → Word} {cell sp d e st code : Word} {n c : Nat} {R : List (Word × Nat)} {x : Text}
  {ts : List Text}

/-- The length of a string is a word. -/
theorem StringAt.word {a : Word} {bs : List (Word × Nat)} (h : StringAt p H a n bs m) :
    (readLE m (a + 8#64) 8).toNat = n := by
  obtain ⟨size, _, _, ⟨_, short, _⟩ | ⟨cap, _, fit, small, _⟩⟩ := h
  all_goals
    rw [size]
    exact toNat_small (by first | omega | (unfold largeLimit at small; omega))

/-- The strings of a rejected state exist. -/
theorem RejectedState.live (h : RejectedState p H st code m1 m) (short : ShortState st m)
    (step : Since H [] R c m1 m) (taken : H.Owned m1 st 72) : ∃ x y : Text,
      x.at_ = st + 8#64 ∧ y.at_ = st + 40#64 ∧ x.size + 1 ≤ 57344 ∧ y.size + 1 ≤ 57344 ∧
        Texts p H R c [y, x] m1 m := by
  obtain ⟨_, _, n, k, bs, cs, one, two, newOne, newTwo, apart⟩ := h
  obtain ⟨first, second⟩ := short
  have sizeOne := one.word
  have sizeTwo := two.word
  rw [BitVec.add_assoc] at sizeOne sizeTwo
  refine ⟨⟨st + 8#64, n, bs⟩, ⟨st + 40#64, k, cs⟩, rfl, rfl, sizeOne ▸ first, sizeTwo ▸ second,
    step, by simpa using ⟨two, one⟩,
    List.forall_mem_cons.mpr ⟨newTwo, List.forall_mem_cons.mpr ⟨newOne, by simp⟩⟩,
    by simpa using ⟨taken.field 40 32 (by decide), taken.field 8 32 (by decide)⟩, ?_⟩
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
  simp only [List.mem_singleton, forall_eq]
  exact ⟨by region, apart⟩

/-- A call of the copy constructor of `std::string` in a reject path. -/
theorem Texts.copyOf (h : Texts p H R c ts m1 m) (host : Host p lib cell m)
    (code : Linked p CoreBlockRV64.image m) (heaps : lib.Covers (heapLibrary H)) (mem : x ∈ ts)
    (at_ : x.at_ = e) (small : x.size + 1 ≤ 57344)
    (stack : Owned p.readable p.writable 16 (sp - 4272#64, 4272))
    (stackTaken : H.Owned m1 (sp - 4272#64) 4272) (stackIn : ∃ r ∈ R, Part (below sp) r)
    (own : Owned p.readable p.writable 8 (d, 32)) (taken : H.Owned m1 d 32)
    (inside : ∃ r ∈ R, Part (d, 32) r) (gap : Apart (below sp) (d, 32))
    (source : Owned p.readable p.writable 8 (e, 32))
    (off : ∀ t ∈ ts, Apart (d, 32) (t.at_, 32) ∧ Apart (below sp) (t.at_, 32))
    (room : ∃ j, H.room m (j + 1)) (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = sp) (w10 : w 10 = d)
    (w11 : w 11 = e) :
    Leads p lib ⟨coreRV64StringCopyBase, w, m⟩
      (Handed H ⟨coreRV64StringCopyBase, w, m⟩ [(d, 32), below sp] fun _ heap =>
        Since H [] [(d, 32), below sp] 1 m heap ∧
        ∃ t : Text, t.at_ = d ∧ t.size = x.size ∧ Texts p H R (c + 1) (t :: ts) m1 heap) := by
  subst at_
  have part : Part (sp - 4160#64, 4160) (below sp) := by region
  have inner : H.Owned m (sp - 4160#64) 4160 :=
    taken_part (h.step.owned stackTaken) part
  have string := h.live x mem
  have new := h.new x mem
  have site : CopySite p H x.size w m := by
    refine ⟨w1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨x.blocks, ?_, fun q block => ?_⟩, small, room⟩
      <;> simp only [w2, w10, w11]
    · region
    · exact inner
    · exact own
    · exact h.step.owned taken
    · exact gap.mono part
    · exact source
    · exact h.step.owned (h.slot x mem)
    · exact (off x mem).2.mono part
    · exact (off x mem).1
    · exact string
    · exact ⟨((new q block).apart (taken_part stackTaken part)).symm,
        ((new q block).apart taken).symm⟩
  refine (leads_stringCopy host code heaps site).mono ?_
  rintro t ⟨back, _, step, bs, string, new⟩
  rw [w2, w10] at step
  rw [w10] at string
  have step : Since H [] [(d, 32), below sp] 1 m t.mem := step.parts (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq_or_imp, forall_eq]
    exact ⟨.inl .refl, .inr part⟩)
  refine ⟨back, step.keeps, step, ⟨d, x.size, bs⟩, rfl, rfl, h.push step ?_ ?_ string new taken
    fun u mem => (off u mem).1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨inside, stackIn⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact fun u mem => off u mem

/-- A call of one of the functions that print. -/
theorem Texts.made (h : Texts p H R c ts m1 m) (k : Maker) (cover : lib.Covers (makerLibrary H))
    (stack : Owned p.readable p.writable 16 (sp - 16384#64, 16384))
    (stackTaken : H.Owned m1 (sp - 16384#64) 16384)
    (stackIn : ∃ r ∈ R, Part (sp - 16384#64, 16384) r)
    (own : Owned p.readable p.writable 8 (d, 32)) (taken : H.Owned m1 d 32)
    (inside : ∃ r ∈ R, Part (d, 32) r) (gap : Apart (sp - 16384#64, 16384) (d, 32))
    (off : ∀ t ∈ ts, Apart (d, 32) (t.at_, 32) ∧ Apart (sp - 16384#64, 16384) (t.at_, 32))
    (args : k.Arguments p H w m) (room : ∃ j, H.room m (j + 4)) (w1 : (w 1).toNat % 2 = 0)
    (w2 : w 2 = sp) (w10 : w 10 = d) :
    Leads p lib ⟨k.base, w, m⟩
      (Handed H ⟨k.base, w, m⟩ [(d, 32), (sp - 16384#64, 16384)] fun _ heap =>
        Since H [] [(d, 32), (sp - 16384#64, 16384)] 4 m heap ∧
        ∃ t : Text, t.at_ = d ∧ t.size + 1 ≤ 57344 ∧ Texts p H R (c + 4) (t :: ts) m1 heap) := by
  have site : MakerSite p H k w m := by
    refine ⟨?_, ?_, ?_, ?_, args, room⟩ <;> simp only [w2, w10]
    · exact own
    · exact h.step.owned taken
    · exact h.step.owned stackTaken
    · exact gap
  refine (leads_maker k cover w1 (by rwa [w2]) site).mono ?_
  rintro t ⟨back, _, step, n, bs, small, string, new⟩
  rw [w2, w10] at step
  rw [w10] at string
  refine ⟨back, step.keeps, step, ⟨d, n, bs⟩, rfl, small, h.push step ?_ ?_ string new taken
    fun u mem => (off u mem).1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨inside, stackIn⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact fun u mem => off u mem

end BtcLean.Impl.ISA.RV64.Chain

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell : Word} {params : PowParams} {b : BtcLean.Block} {c d : Nat}
  {tx : Tx}

/-- The places of this reject path. -/
theorem Site.wide (site : Site p H params b r m) :
    Desk p H (ranges r) (r 2 - 368#64) (r 11) (r 2 - 320#64) (r 2 - 224#64) m := by
  have ⟨_, stack, taken, _, _, _, _, _, _, _, _, ⟨state, stateTaken, _, _, _⟩, gap, _, _, _, _, _,
    _, _, _⟩ := site
  have low : r 2 - 368#64 - 4272#64 = r 2 - 4640#64 := by
    rw [BitVec.sub_sub]
    rfl
  constructor
  case stackIn => exact ⟨(r 2 - 16752#64, 16752), by simp, by rw [low]; region⟩
  case stateIn => exact ⟨_, .tail _ (.head _), .refl⟩
  case oneIn => exact ⟨(r 2 - 16752#64, 16752), by simp, by region⟩
  case twoIn => exact ⟨(r 2 - 16752#64, 16752), by simp, by region⟩
  all_goals
    try rw [low]
    first
      | region
      | exact stateTaken
      | exact taken_part taken (by region)

/-- The registers of this reject path. -/
structure MessageRegs (cell : Word) (r u : Nat → Word) : Prop extends Regs cell r u where
  /-- The reason. -/
  u18 : u 18 = r 2 - 320#64
  /-- The text of the hash. -/
  u21 : u 21 = r 2 - 288#64
  /-- The reason of the transaction. -/
  u25 : u 25 = r 2 - 184#64

/-- The function builds its message. The strings `ts` exist and have cost `c` requests. -/
structure Printing (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (c : Nat)
    (ts : List Text) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : Saved p lib cell r heap
  /-- The registers. -/
  regs : MessageRegs cell r u
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- The state has no verdict yet. -/
  fresh : FreshState p H (r 11) heap
  /-- The strings. -/
  strings : Texts p H (ranges r) c ts m heap

/-- The four strings of the first half. -/
structure Quartet (r : Nat → Word) (x y z t : Text) : Prop where
  /-- The reason of the transaction. -/
  x1 : x.at_ = r 2 - 184#64
  /-- The message of the transaction. -/
  y1 : y.at_ = r 2 - 152#64
  /-- The reason. -/
  z1 : z.at_ = r 2 - 320#64
  /-- The text of the hash. -/
  t1 : t.at_ = r 2 - 288#64
  /-- They are short. -/
  small : x.size + 1 ≤ 57344 ∧ y.size + 1 ≤ 57344 ∧ z.size + 1 ≤ 57344 ∧ t.size + 1 ≤ 57344

set_option maxRecDepth 65536 in
/-- The copy of the reason and the text of the hash. -/
theorem messageHalf (site : Site p H params b r m) (heaps : lib.Covers (CoreSpend.heapLibrary H))
    (makers : lib.Covers (makerLibrary H)) (now : Failed p lib H cell d r m tx u heap)
    (room : ∃ k, H.room m (k + (d + 12))) :
    Leads p lib ⟨coreRV64CheckBlockBase + 726#64, u, heap⟩
      (Reached (coreRV64CheckBlockBase + 776#64) fun u heap =>
        ∃ x y z t, Quartet r x y z t ∧
          Printing p lib H cell (d + 5) [t, z, y, x] r m u heap) := by
  have desk := site.wide
  have stack := site.stack
  have stackTaken := site.stackTaken
  have stateGap := site.stateGap
  obtain ⟨⟨saved, ⟨u2, u9, u20, kept⟩, later, step, fresh⟩, u25, ⟨a, cursor, ref⟩, rejected,
    short⟩ := now
  obtain ⟨x, y, x1, y1, xs, ys, strings⟩ := rejected.live short step
    (taken_part stackTaken (by region))
  have code := saved.code
  have host := saved.host
  have code' := code .checkBlock
  have host' := host
  obtain ⟨slot', slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have result := rejected.result
  replace x1 : x.at_ = r 2 - 184#64 := by rw [x1]; bv_omega
  replace y1 : y.at_ = r 2 - 152#64 := by rw [y1]; bv_omega
  have low : r 2 - 368#64 - 4272#64 = r 2 - 4640#64 := by rw [BitVec.sub_sub]; rfl
  have low' : r 2 - 368#64 - 16384#64 = r 2 - 16752#64 := by rw [BitVec.sub_sub]; rfl
  rv_run code'
  rv_run code'
  rv_heap (strings.copyOf (cell := cell) (d := r 2 - 320#64) (sp := r 2 - 368#64) (x := x) host
    code heaps (by simp) x1 xs desk.stack desk.stackTaken desk.stackIn desk.one desk.oneTaken
    desk.oneIn desk.oneGap (by region) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, x1, y1]
      exact ⟨⟨by region, by region⟩, by region, by region⟩)
    (strings.room room 1 (by omega))) with q out same keeps ⟨step1, z, z1, zs, now⟩
  have fresh := fresh.since step1 (by simpa using ⟨desk.stateOne.symm, desk.stateGap⟩)
  have mine := taken_part stackTaken (show Part (r 2 - 368#64, 8) _ by region)
  have copy := step1.copy (step.owned mine) (by simpa using ⟨by region, by region⟩)
  have frame := taken_part stackTaken (show Part (r 2 - 120#64, 120) _ by region)
  have saved := saved.copied host code (step1.copy (step.owned frame)
    (by simpa using ⟨by region, by region⟩)) (fixed_copy same guardFixed)
  obtain ⟨⟨shown, fixed⟩, e, ptr, object⟩ := ref
  have hash : Shown p.readable 1 (e + 57#64, 32) :=
    shown_slice object.object.shown (o := 57) (k := 32) (by decide)
  have wide : H.Owned m (r 2 - 368#64 - 16384#64) 16384 := by
    rw [low']
    exact taken_part stackTaken (by region)
  rv_run code'
  rv_heap (now.made (d := r 2 - 288#64) (sp := r 2 - 368#64) .hash makers (by region)
    wide ⟨(r 2 - 16752#64, 16752), by simp, by region⟩ (by region)
    (taken_part stackTaken (by region)) ⟨(r 2 - 16752#64, 16752), by simp, by region⟩
    (by region) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, x1, y1,
        z1]
      exact ⟨⟨by region, by region⟩, ⟨by region, by region⟩, by region, by region⟩)
    (args := by dsimp only [Maker.Arguments]; rv_fact; exact hash)
    (now.room room 4 (by omega))) with q out same keeps ⟨step2, t, t1, ts, now⟩
  have fresh := fresh.since step2 (by
    simpa using ⟨by region, stateGap.mono (by region)⟩)
  have saved := saved.copied host code (step2.copy (step1.owned (step.owned frame))
    (by simpa using ⟨by region, by region⟩)) (fixed_copy same guardFixed)
  refine leads_pause (known := fun heap => Saved p lib cell r heap ∧ Later p m heap ∧
    FreshState p H (r 11) heap ∧ Texts p H (ranges r) (d + 5) [t, z, y, x] m heap)
    ⟨saved, later, fresh, now⟩ ?_
  rintro fin ⟨saved, later, fresh, now⟩
  refine .done ⟨rfl, x, y, z, t, ⟨x1, y1, z1, t1, xs, ys, by omega, ts⟩, saved, ?_, later, fresh,
    now⟩
  constructor
  case toRegs =>
    constructor
    case kept => dsimp only; rv_keeps
    all_goals rv_fact
  all_goals rv_fact

/-- The registers after the call of `ValidationState::Invalid`. -/
structure DropRegs (cell : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 368#64
  /-- The address of the guard. -/
  u20 : u 20 = cell
  /-- The result false. -/
  u10 : u 10 = 0#64
  /-- The message. -/
  u8 : u 8 = r 2 - 224#64
  /-- The reason. -/
  u18 : u 18 = r 2 - 320#64
  /-- The message of the transaction. -/
  u19 : u 19 = r 2 - 152#64
  /-- The text of the hash. -/
  u21 : u 21 = r 2 - 288#64
  /-- The copy of the message of the transaction. -/
  u22 : u 22 = r 2 - 256#64
  /-- The reason of the transaction. -/
  u25 : u 25 = r 2 - 184#64
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4] u r

/-- The block is rejected. The strings `ts` of the function still exist. -/
structure Dropping (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (c : Nat)
    (ts : List Text) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : Saved p lib cell r heap
  /-- The registers. -/
  regs : DropRegs cell r u
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- The state and the strings. -/
  record : Recorded p H (ranges r) (r 11) 1#64 c ts m heap

set_option maxRecDepth 65536 in
/-- The copy of the message, the whole message, and the rejection of the block. -/
theorem messageDone (site : Site p H params b r m)
    (heaps : lib.Covers (CoreSpend.heapLibrary H)) (makers : lib.Covers (makerLibrary H))
    {x y z t : Text} (four : Quartet r x y z t)
    (now : Printing p lib H cell (d + 5) [t, z, y, x] r m u heap)
    (room : ∃ k, H.room m (k + (d + 12))) :
    Leads p lib ⟨coreRV64CheckBlockBase + 776#64, u, heap⟩
      (Reached (coreRV64CheckBlockBase + 832#64) fun u heap =>
        ∃ v e, v.at_ = r 2 - 256#64 ∧ e.at_ = r 2 - 224#64 ∧
          Dropping p lib H cell (d + 12) [e, v, t, z, y, x] r m u heap) := by
  have desk := site.wide
  have stack := site.stack
  have stackTaken := site.stackTaken
  have stateGap := site.stateGap
  obtain ⟨saved, ⟨⟨u2, u9, u20, kept⟩, u18, u21, u25⟩, later, fresh, strings⟩ := now
  obtain ⟨x1, y1, z1, t1, xs, ys, zs, ts⟩ := four
  have texts := site.texts.frozen later
  have code := saved.code
  have host := saved.host
  have code' := code .checkBlock
  have host' := host
  obtain ⟨slot', slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have low : r 2 - 368#64 - 4272#64 = r 2 - 4640#64 := by rw [BitVec.sub_sub]; rfl
  have low' : r 2 - 368#64 - 16384#64 = r 2 - 16752#64 := by rw [BitVec.sub_sub]; rfl
  have frame := taken_part stackTaken (show Part (r 2 - 120#64, 120) _ by region)
  have wide : H.Owned m (r 2 - 368#64 - 16384#64) 16384 := by
    rw [low']
    exact taken_part stackTaken (by region)
  rv_run code'
  rv_heap (strings.copyOf (cell := cell) (d := r 2 - 256#64) (sp := r 2 - 368#64) (x := y) host
    code heaps (by simp) y1 ys desk.stack desk.stackTaken desk.stackIn (by region)
    (taken_part stackTaken (by region)) ⟨(r 2 - 16752#64, 16752), by simp, by region⟩
    (by region) (by region) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, x1, y1,
        z1, t1]
      exact ⟨⟨by region, by region⟩, ⟨by region, by region⟩, ⟨by region, by region⟩, by region,
        by region⟩)
    (strings.room room 1 (by omega))) with q out same keeps ⟨step1, v, v1, vs, now⟩
  have fresh := fresh.since step1 (by simpa using ⟨by region, stateGap.mono (by region)⟩)
  have saved := saved.copied host code (step1.copy (strings.step.owned frame)
    (by simpa using ⟨by region, by region⟩)) (fixed_copy same guardFixed)
  have first : ∃ n bs, n + 1 ≤ 57344 ∧ StringAt p H (r 2 - 288#64) n bs out :=
    ⟨_, _, ts, t1 ▸ now.live t (by simp)⟩
  have second : ∃ n bs, n + 1 ≤ 57344 ∧ StringAt p H (r 2 - 256#64) n bs out :=
    ⟨_, _, vs ▸ ys, v1 ▸ now.live v (by simp)⟩
  have firstOwn : Shown p.readable 8 (r 2 - 288#64, 32) := by region
  have secondOwn : Shown p.readable 8 (r 2 - 256#64, 32) := by region
  rw [show r 2 - 288#64 = r 2 + 18446744073709551328#64 by bv_omega] at first firstOwn
  rw [show r 2 - 256#64 = r 2 + 18446744073709551360#64 by bv_omega] at second secondOwn
  rv_run code'
  rv_heap (now.made (d := r 2 - 224#64) (sp := r 2 - 368#64) .pair makers (by region)
    wide ⟨(r 2 - 16752#64, 16752), by simp, by region⟩ (by region)
    (taken_part stackTaken (by region)) ⟨(r 2 - 16752#64, 16752), by simp, by region⟩
    (by region) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, x1, y1,
        z1, t1, v1]
      exact ⟨⟨by region, by region⟩, ⟨by region, by region⟩, ⟨by region, by region⟩,
        ⟨by region, by region⟩, by region, by region⟩)
    (args := by
      dsimp only [Maker.Arguments]
      refine ⟨⟨by rv_fact, texts⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · rv_fact
        exact firstOwn
      · rv_fact
        exact first
      · rv_fact
        exact secondOwn
      · rv_fact
        exact second)
    (now.room room 4 (by omega))) with q out same keeps ⟨step2, e, e1, es, now⟩
  have fresh := fresh.since step2 (by simpa using ⟨by region, stateGap.mono (by region)⟩)
  have saved := saved.copied host code (step2.copy (step1.owned (strings.step.owned frame))
    (by simpa using ⟨by region, by region⟩)) (fixed_copy same guardFixed)
  rv_run code'
  rv_heap (desk.invalidAmong (cell := cell) .block now z1 e1 (by simp) (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, x1, y1,
        z1, t1, v1, e1, below, low]
      exact ⟨⟨by region, by region⟩, ⟨by region, by region⟩, ⟨by region, by region⟩,
        ⟨by region, by region⟩, ⟨by region, by region⟩, by region, by region⟩)
    ⟨zs, es⟩ fresh host code heaps (now.room room 2 (by omega)))
    with q out same keeps ⟨q10, ⟨step3, short⟩, now⟩
  have saved := saved.copied host code (step3.copy
    (step2.owned (step1.owned (strings.step.owned frame)))
    (by simpa using ⟨(stateGap.mono (by region)).symm, by region⟩))
    (fixed_copy same guardFixed)
  refine .done ⟨rfl, v, e, v1, e1, saved, ?_, later, now⟩
  constructor
  case kept => dsimp only; rv_keeps
  all_goals rv_fact

/-- The return of a string keeps the rest of the caller's memory. -/
theorem kept_drop {R : List (Word × Nat)} {sp st a code : Word} {n : Nat} {x : Text}
    {vs : List Text} (h : Recorded p H R st code c (x :: vs) m mid)
    (step : Since H x.blocks [below sp] 0 mid heap) (taken : H.Owned m a n)
    (gap : Apart (below sp) (a, n)) : Copy mid heap a a n := by
  obtain ⟨_, _, u, v, _, _, texts⟩ := h
  exact fun _ lt => step.keeps.byte (texts.step.owned taken) (fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact ((texts.new x (by simp) q mem).apart taken).reads
    · rw [List.mem_singleton] at mem
      exact mem ▸ gap.reads) lt

set_option hygiene false in
/-- One string is returned. The arguments are its place, the fact about it, and the facts about
the others. -/
local macro "drop_string " a:term:max at_:ident "[" others:ident,* "]" : tactic => `(tactic|
  (rv_run code'
   obtain ⟨_, _, _, _, texts⟩ := now.texts
   rv_heap (texts.dispose (cell := cell) (a := $a) (by simp) $at_ host code heaps
     desk.stack desk.stackTaken (by region) (by region)) with q out same keeps step
   have saved := saved.copied host code (kept_drop now step frame (by region))
     (fixed_copy same guardFixed)
   have now := now.pop (us := []) desk step (by
     simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
       forall_eq, false_imp_iff, implies_true, $[$others:ident],*, below, low]
     try exact ⟨by region, by region, by region, by region, by region⟩
     try exact ⟨by region, by region, by region, by region⟩
     try exact ⟨by region, by region, by region⟩
     try exact ⟨by region, by region⟩
     try region)))

set_option maxRecDepth 65536 in
/-- The six strings are returned. -/
theorem messageDropped (site : Site p H params b r m)
    (heaps : lib.Covers (CoreSpend.heapLibrary H)) {x y z t v e : Text}
    (four : Quartet r x y z t) (v1 : v.at_ = r 2 - 256#64) (e1 : e.at_ = r 2 - 224#64)
    (now : Dropping p lib H cell c [e, v, t, z, y, x] r m u heap) :
    Leads p lib ⟨coreRV64CheckBlockBase + 832#64, u, heap⟩
      (Reached (coreRV64CheckBlockBase + 216#64) fun u heap =>
        Saved p lib cell r heap ∧ Refused p lib H cell c (ranges r) r m u heap) := by
  have desk := site.wide
  have stack := site.stack
  have stackTaken := site.stackTaken
  obtain ⟨saved, ⟨u2, u20, u10, u8, u18, u19, u21, u22, u25, kept⟩, later, now⟩ := now
  obtain ⟨x1, y1, z1, t1, _, _, _, _⟩ := four
  have code := saved.code
  have host := saved.host
  have code' := code .checkBlock
  have host' := host
  obtain ⟨slot', slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have low : r 2 - 368#64 - 4272#64 = r 2 - 4640#64 := by rw [BitVec.sub_sub]; rfl
  have frame := taken_part stackTaken (show Part (r 2 - 120#64, 120) _ by region)
  drop_string (r 2 - 224#64) e1 [v1, t1, z1, y1, x1]
  drop_string (r 2 - 256#64) v1 [t1, z1, y1, x1]
  drop_string (r 2 - 288#64) t1 [z1, y1, x1]
  drop_string (r 2 - 320#64) z1 [y1, x1]
  drop_string (r 2 - 152#64) y1 [x1]
  drop_string (r 2 - 184#64) x1 [x1]
  rv_run code' 216
  refine .done ⟨rfl, saved, ?_, ?_, ?_, ?_, host, code, later, now.finish.1, now.finish.2⟩
  case refine_4 => dsimp only; rv_keeps
  all_goals rv_fact

/-- A bad transaction. The function prints its reason and rejects the block. -/
theorem message (site : Site p H params b r m) (heaps : lib.Covers (CoreSpend.heapLibrary H))
    (makers : lib.Covers (makerLibrary H)) (now : Failed p lib H cell d r m tx u heap)
    (room : ∃ k, H.room m (k + (d + 12))) :
    Leads p lib ⟨coreRV64CheckBlockBase + 726#64, u, heap⟩
      (Reached (coreRV64CheckBlockBase + 216#64) fun u heap =>
        Saved p lib cell r heap ∧ Refused p lib H cell (d + 12) (ranges r) r m u heap) := by
  refine (messageHalf site heaps makers now room).bind ?_
  rintro ⟨_, w, fin⟩ ⟨pc, x, y, z, t, four, now⟩
  dsimp only at pc now
  subst pc
  refine (messageDone site heaps makers four now room).bind ?_
  rintro ⟨_, w, fin⟩ ⟨pc, v, e, v1, e1, now⟩
  dsimp only at pc now
  subst pc
  exact messageDropped site heaps four v1 e1 now

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock

import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockAccept
import BtcLean.Impl.ISA.RV64.Chain.BtcdProcessReturn
import BtcLean.Impl.ISA.RV64.Chain.Go.Prefix
import BtcLean.Impl.ISA.RV64.Chain.HoldFound
import BtcLean.Impl.ISA.RV64.Chain.HoldHash
import BtcLean.Impl.ISA.RV64.Chain.HoldReads
import BtcLean.Impl.ISA.RV64.Chain.HoldStart
import BtcLean.Impl.ISA.RV64.Chain.HoldWork
import BtcLean.Impl.ISA.RV64.Chain.ProcessCode
import BtcLean.Impl.ISA.RV64.Chain.ProcessGiven
import BtcLean.Impl.ISA.RV64.Chain.ProcessLibs
import BtcLean.Impl.ISA.RV64.Chain.ProcessStarted

/-!
  # The start of btcd's ProcessBlock

  Checked claims:
  * `leads_processStart`: the function takes the lock and gets the hash of the block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {S : Given}
  {ks : List (Word × Nat)} {s : BestStore} {t b i v x d g w : Word} {W : Word → Word}
  {c : CoinState} {depth cost j : Nat} {u : Nat → Word} {m : Memory} {B : BtcLean.Block}
  {f : List (BitVec 8) → Word} {Z : SetView} {times : Nat → Prop}
  {T : Hash256 → List BlockHeader} {sp : Word}

/-- A 32-bit load of flags that skip no check. -/
private theorem flags_low (a : Word) (h : a &&& 3#64 = 0#64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 a) &&& 1#64 = 0#64 ∧
      BitVec.setWidth 64 (BitVec.setWidth 32 a) &&& 2#64 = 0#64 := by
  bv_decide

/-- The same run may take the current memory as the memory of the ranges that it reads. -/
private theorem HoldRun.rebase {H : HoldSite} {f n : List (Word × Nat)} {l : List BlockHeader}
    {e : Nat} {q : Nat → Word} {heap : Memory}
    (run : HoldRun G V C S H f n s t l W c depth e q heap) :
    HoldRun G V C S { H with base := heap } f n s t l W c depth e q heap :=
  ⟨{ run.toHoldState with quiet := fun _ _ => same_refl }, run.coins⟩

/-- The rest of the run may use the local variables. -/
private theorem leads_slots {back y z pc : Word} {q : Nat → Word} {heap : Memory}
    {post : State → Prop} (slots : ProcessSlots sp back y z (readLE heap (sp + 60#64) 4) heap)
    (rest : ProcessSlots sp back y z (readLE heap (sp + 60#64) 4) heap → Leads G.p G.lib ⟨pc, q, heap⟩ post) :
    Leads G.p G.lib ⟨pc, q, heap⟩ post := rest slots

/-- The rest of the run may use that a range is unchanged. -/
private theorem leads_same {r : Word × Nat} {pc : Word} {q : Nat → Word} {first heap : Memory}
    {post : State → Prop} (same : Same r first heap)
    (rest : Same r first heap → Leads G.p G.lib ⟨pc, q, heap⟩ post) :
    Leads G.p G.lib ⟨pc, q, heap⟩ post := rest same

/-- The fixed values of ProcessBlock. -/
abbrev processOpen (u : Nat → Word) (m : Memory) (cost : Nat) (b i v x sp : Word)
    (ks old : List (Word × Nat)) : HoldSite :=
  holdOpen u m cost b i v sp
    [(u 2 + 8#64, 24), (b + 240#64, 16), (b + 124#64, 24), (x + 8#64, 64)] [(x + 8#64, 64)] ks old

set_option maxRecDepth 65536 in
/-- The function takes the lock and gets the hash of the block. It reads the ranges `ks`. -/
theorem leads_processStart (libs : ProcessLibs G V C O b g w)
    (given : ProcessGiven G V C S b i v d g w Z times) (code : ProcessCode G C O m)
    (deep : G.deep + 648 ≤ depth)
    (ready : Ready G S u m (joinRanges u b i v x) (ks ++ s.ranges) (depth + 216) cost)
    (able : ∀ r ∈ ks ++ s.ranges, Able G S r)
    (spill : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24))
    (lock : Owned G.p.readable G.p.writable 4 (b + 124#64, 24)) (off : Off G (v, 32))
    (far : ∀ r ∈ ks, Away r s.ranges) (offs : ∀ r ∈ ks, Off G r)
    (index : BestIndex G V S m i v s t (C.after c.chain).headers W)
    (coins : C.holds S m b s.coins c) (box : BlockBoxAt G S x B)
    (cells : BlockCells G S m [] x B j) (shown : Shown G.p.readable 1 (S.data x, 1))
    (free : LockAt m (b + 124#64) 0#64 0#64 0#64) (a₀ : u 10 = b) (a₁ : u 11 = x)
    (thread : u 27 = G.thread) (cheap : 2 * G.fee ≤ cost) (at_ : sp = u 2 - 216#64) :
    Leads G.p G.lib ⟨btcdRV64BlockProcessBase, u, m⟩ fun o => o.pc = 0x2edb2a#64 ∧
      ∃ S' N H' e, cost - 2 * G.fee ≤ e ∧
        ProcessStarted G V C S (processOpen u m cost b i v x sp ks s.ranges) s t W c depth e (u 1)
          x (BitVec.setWidth 64 (BitVec.setWidth 32 (u 12))) B j ks S' N H' o.regs o.mem ∧
        ProcessCode G C O o.mem := by
  have lib := libs.best.index
  have coins' := libs.best.coins
  have rt := libs.best.rt
  have parts := process_parts code.block
  have jumps := code.best.jumps
  have locks := code.best.locks
  have hashCode := code.hash
  have top : u 2 = sp + 216#64 := by rw [at_, BitVec.sub_add_cancel]
  have eq : u 2 + 8#64 = sp + 224#64 := by
    rw [top, BitVec.add_assoc]
    rfl
  obtain ⟨run, grants⟩ := Ready.hold (gs := [(x + 8#64, 64)]) ready able (d := depth) (n := 216)
    le_rfl (by decide) at_ given.best.site off far offs index coins
  have frame := ready.stack.owned (n := 216) (by omega) (by decide)
  rw [show u 2 - BitVec.ofNat 64 216 = sp from at_.symm] at frame
  have low : (readLE S.start (G.thread + 16#64) 8).toNat < (sp + 128#64).toNat := by
    rw [at_, show u 2 - 216#64 + 128#64 = u 2 + 18446744073709551528#64 by bv_omega]
    exact ready.stack.bound_below (n := 88) rfl (by omega)
  replace run := run.perm (f' := (x + 8#64, 64) ::
    processFrame (processOpen u m cost b i v x sp ks s.ranges)) (by
    dsimp only [processFrame]
    rw [eq]
    exact (List.perm_append_comm (l₁ := [(sp, 216), (sp + 224#64, 24), (b + 240#64, 16),
      (b + 124#64, 24)]) (l₂ := [(x + 8#64, 64)])).symm)
  have guard := run.now.world.guard
  have guard_in := run.now.world.guard_in
  have still := run.now.world.still
  have first := given.best.first
  have cell := cells.own
  have spill' : Owned G.p.readable G.p.writable 8 (sp + 224#64, 24) := eq ▸ spill
  go_run
  rw [ite_eq_left low]
  go_run
  refine leads_read (a := sp) (w := u 1) (z := 8) (by simp only [readMemory]) fun back => ?_
  refine leads_read (a := sp + 224#64) (w := b) (z := 8) (by simp only [readMemory])
    fun chain => ?_
  refine leads_read (a := sp + 232#64) (w := x) (z := 8) (by simp only [readMemory])
    fun block => ?_
  refine leads_read (a := sp + 240#64) (w := BitVec.setWidth 64 (BitVec.setWidth 32 (u 12)))
    (z := 4) (by simp only [readMemory, BitVec.ushiftRight_zero]) fun flags => ?_
  refine leads_read (a := sp + 200#64) (w := b + 124#64) (z := 8) (by simp only [readMemory])
    fun at_lock => ?_
  have raw := cells.raw
  have plain := cells.plain
  have pointer := cells.hash
  hold_facts
  hold_call (run.scratch lib coins' ?_ ?_ ?_).take (p := b + 124#64) lib coins' locks ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ with [q₁, heap] taken
  · exact free.same (by region)
  have cellSame : Same (x + 8#64, 64) m heap := by region
  have back₁ : readLE heap sp 8 = u 1 :=
    (Same.read (r := (sp, 8)) (by region) (by region)).trans back
  have chain₁ : readLE heap (sp + 224#64) 8 = b :=
    (Same.read (r := (sp + 224#64, 24)) (by region) (by region)).trans chain
  have block₁ : readLE heap (sp + 232#64) 8 = x :=
    (Same.read (r := (sp + 224#64, 24)) (by region) (by region)).trans block
  have flags₁ : readLE heap (sp + 240#64) 4 = BitVec.setWidth 64 (BitVec.setWidth 32 (u 12)) :=
    (Same.read (r := (sp + 224#64, 24)) (by region) (by region)).trans flags
  go_run
  refine leads_slots (sp := sp) (back := u 1) (y := b) (z := x) ?_ fun slots => ?_
  · exact ⟨by simp only [readMemory], by simp only [readMemory],
      by simp only [readMemory], rfl,
      by simp only [readMemory], by simp only [readMemory], by simp only [readMemory]⟩
  refine leads_read (a := sp + 240#64) (w := BitVec.setWidth 64 (BitVec.setWidth 32 (u 12)))
    (z := 4) (by simp only [readMemory]) fun given_flags => ?_
  by_cases stored : readLE m (x + 56#64) 8 = 0#64
  · refine leads_same (r := (x + 8#64, 64)) (first := m) (by region) fun mid => ?_
    hold_call (run.scratch lib coins' ?_ ?_ ?_).hashNew (h := B.header) rt lib coins'
      given.sanity.hashes given.sanity.types.hash code.best.jumps code.hash ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ with [q₂, heap₂] got
    · exact box.own
    · exact shown_prefix box.shown (by omega) rfl
    · exact box.msg.header
    obtain ⟨write, at_ptr, bytes⟩ := got
    have quiet := run.quiet
    have live := run.now.live
    have apart₁ : ([(i + 24#64, 24), (i + 56#64, 8), (v, 32)] ++ (q₂ 10, 32) ::
        (x + 8#64, 64) :: processFrame (processOpen u m cost b i v x sp ks s.ranges)).Pairwise
          Apart := run.apart
    obtain ⟨run, pool₁, away⟩ := run.release
    have made : ∀ r ∈ [(q₂ 10, 32)], Fresh G m heap₂ [] r := run.now.made
    have len : B.header.hash.bytes.length = 32 := B.header.hash.length_val
    have far₁ : ∀ r ∈ holdRanges i v ((x + 8#64, 64) ::
        processFrame (processOpen u m cost b i v x sp ks s.ranges)), Away r [(q₂ 10, 32)] :=
      fun r mem => List.forall_mem_singleton.mpr (Apart.symm (List.rel_of_pairwise_cons
        ((List.pairwise_middle Apart.symm).mp apart₁) mem))
    have far₂ : ∀ r ∈ ks ++ s.ranges, Away r [(q₂ 10, 32)] := fun r mem =>
      List.forall_mem_singleton.mpr ((made _ (.head _)).apart (N := ks ++ s.ranges)
        (fun t mem y hit => (ready.shown t mem y hit).live) (fun _ mem => (nomatch mem)) r mem).symm
    have more : Extends S (S.keep heap₂ [(q₂ 10, 32)]) := extends_keep run.now.world.still
    obtain ⟨run, grants₂, next⟩ := run.fix coins' grants made far₁ far₂ far
      fun r mem => List.mem_append_right _ (List.mem_append_left _ mem)
    have origin : ∀ r ∈ [(x + 8#64, 64)],
        Fresh G m heap₂ ([(x + 8#64, 64)] ++ (ks ++ s.ranges)) r := fun r mem y hit => by
        obtain rfl := List.mem_singleton.mp mem
        have able := run.now.able (x + 8#64, 64) (by simp [processFrame]) y hit
        have live := (run.now.held (x + 8#64, 64) (by simp [processFrame]) y hit).live
        exact ⟨able.1, able.2.1, live, fun _ => ⟨_, List.mem_append_left _ (.head _), hit⟩⟩
    refine .done ⟨rfl, S.keep heap₂ [(q₂ 10, 32)], [(q₂ 10, 32)],
      { (processOpen u m cost b i v x sp ks s.ranges).rest heap₂ (cost - 2 * G.fee)
          ((x + 8#64, 64) :: processFrame (processOpen u m cost b i v x sp ks s.ranges)) ks
          s.ranges with old := [(x + 8#64, 64)] ++ (ks ++ s.ranges) },
      cost - 2 * G.fee, le_rfl, ?_, code⟩
    dsimp only
    exact
      { inputs := .keep more made
        next := next.older origin
        live := live
        same := ⟨rfl, rfl, rfl, rfl⟩
        base := rfl
        run := run.older [(x + 8#64, 64)]
        slots := ⟨_, slots.same (by region) (by region) (by region) (by region) (by region)⟩
        flags := (Same.read (r := (sp + 224#64, 24)) (by region) (by region)).trans given_flags
        taken := taken.same (by region)
        cells := ⟨cells.own, (cells.raw.same (by region)).lift more,
          (cells.plain.same (by region)).lift more,
          .inr (by
            rw [at_ptr]
            exact ⟨(made _ (.head _)).ne_zero (by decide),
              ⟨by rw [len]; exact write.toShown, by rw [len]; exact keep_within (.head _), bytes⟩⟩),
          (Same.read (r := (x + 64#64, 8)) (by region) (by region)).trans cells.height⟩
        text := ⟨by rw [len]; exact write.toShown, by rw [len]; exact keep_within (.head _), bytes⟩
        quiet := quiet
        grants := grants₂
        old := fun r mem => List.mem_append_right _ (List.mem_append_left _ mem)
        held := .head _ }
  · have text : Text G S (readLE m (x + 56#64) 8) B.header.hash.bytes := by
      rcases cells.hash with (zero | ⟨_, mem, _⟩) | ⟨_, text⟩
      · exact absurd zero stored
      · exact nomatch mem
      · exact text
    refine leads_read (a := x + 56#64) (w := readLE m (x + 56#64) 8) (z := 8)
      (Same.read (r := (x + 8#64, 64)) (by region) (by region)) fun hash => ?_
    refine leads_same (r := (x + 8#64, 64)) (first := m) (by region) fun mid => ?_
    hold_call (run.scratch lib coins' ?_ ?_ ?_).hashKnown lib coins' code.hash ?_ ?_ ?_ ?_ ?_ ?_
      with [q₂, heap₂] got
    · rw [hash]
      exact stored
    have front : Same (x + 8#64, 48) m heap₂ := by region
    have back₂ : Same (x + 64#64, 8) m heap₂ := by region
    refine .done ⟨rfl, S, [], { processOpen u m cost b i v x sp ks s.ranges with base := heap₂ },
      cost, Nat.sub_le _ _, ?_, code⟩
    dsimp only
    exact
      { inputs := .nil
        next := HoldNext.refl (G := G) (H := processOpen u m cost b i v x sp ks s.ranges)
        live := fun _ => id
        same := ⟨rfl, rfl, rfl, rfl⟩
        base := rfl
        run := run.rebase
        slots := ⟨_, slots.same (by region) (by region) (by region) (by region) (by region)⟩
        flags := (Same.read (r := (sp + 224#64, 24)) (by region) (by region)).trans given_flags
        taken := taken.same (by region)
        cells := ⟨cells.own, cells.raw.same (by region), cells.plain.same (by region),
          cells.hash.same (got.2.trans hash) (List.Subset.refl _) fun _ mem => (nomatch mem),
          (back₂.read (by region)).trans cells.height⟩
        text := by
          rw [got.1, hash]
          exact text
        quiet := run.quiet
        grants := grants
        old := fun r mem => List.mem_append_right _ (List.mem_append_left _ mem)
        held := List.mem_append_left _ (.head _) }

end BtcLean.Impl.ISA.RV64.Chain

import BtcLean.Impl.ISA.BlockImages.CoreInitRV64
import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.RV64.Chain.Objects.TxAt
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.Frame
import BtcLean.Impl.ISA.RV64.Chain.Scripts.InitSite

/-!
  # The entry and the exit of `Init`

  The function saves its registers and the guard of the stack, moves the vector
  of the spent outputs into the data object and counts the inputs. At the end it
  restores the registers.

  Checked claims:
  * `leads_entry`: from the entry to the head of the loop over the inputs, the
    memory meets `InitFrame` and the registers hold what the loop needs.
  * `leads_exit`: the function restores every saved register and returns.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.BlockImages hiding coreRV64InitDataBase
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell b : Word}
  {m mem : Memory} {r u : Nat → Word} {tx : Tx} {coins : List Coin}
  {outs : List (List UInt8 × Word)}

/-- The words that the function keeps on its stack. `guard` is the value of the
guard of the stack. -/
abbrev InitSaved (r : Nat → Word) (guard : Word) (m : Memory) : Prop :=
  readLE m (r 2 - 88#64) 8 = guard ∧ readLE m (r 2 - 80#64) 8 = r 24 ∧
    readLE m (r 2 - 72#64) 8 = r 23 ∧ readLE m (r 2 - 64#64) 8 = r 22 ∧
      readLE m (r 2 - 56#64) 8 = r 21 ∧ readLE m (r 2 - 48#64) 8 = r 20 ∧
        readLE m (r 2 - 40#64) 8 = r 19 ∧ readLE m (r 2 - 32#64) 8 = r 18 ∧
          readLE m (r 2 - 24#64) 8 = r 9 ∧ readLE m (r 2 - 16#64) 8 = r 8 ∧
            readLE m (r 2 - 8#64) 8 = r 1

private theorem read_null {a : Word} {w : Nat} (zero : ∀ i < w, m (a + BitVec.ofNat 64 i) = 0) :
    readLE m a w = 0#64 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [readLE, ih fun i lt => zero i (by omega), zero w (by omega)]
    simp

private theorem read_fresh {d : Word} (h : Zeros m d 296) (o w : Nat) (fit : o + w ≤ 296) :
    readLE m (d + BitVec.ofNat 64 o) w = 0#64 :=
  read_null fun i lt => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h _ (by omega)

private theorem zeros_three (m : Memory) (a : Word) :
    Zeros (storeLE 8 (storeLE 8 (storeLE 8 m a 0#64) (a + 8#64) 0#64) (a + 16#64) 0#64) a 24 := by
  intro i lt
  have zero : ∀ n : Nat, ((0#64 >>> (8 * n)).truncate 8) = (0 : BitVec 8) := fun n => by simp
  have inside : ∀ k : Nat, k ≤ i → i < k + 8 → k < 24 →
      (a + BitVec.ofNat 64 i - (a + BitVec.ofNat 64 k)).toNat < 8 := by
    intro k low high _
    rw [show a + BitVec.ofNat 64 i - (a + BitVec.ofNat 64 k) = BitVec.ofNat 64 (i - k) by
      rw [show i = k + (i - k) by omega, BitVec.ofNat_add, ← BitVec.add_assoc,
        BitVec.add_comm (a + BitVec.ofNat 64 k), BitVec.add_sub_cancel]
      congr 1
      omega, toNat_small (by omega)]
    omega
  simp only [storeLE]
  split
  · exact zero _
  split
  · exact zero _
  split
  · exact zero _
  rename_i third second first
  obtain low | mid | high : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ 16 ≤ i := by omega
  · have := inside 0 (by omega) (by omega) (by omega)
    rw [BitVec.add_zero] at this
    exact (first this).elim
  · exact (second (inside 8 mid.1 mid.2 (by omega))).elim
  · exact (third (inside 16 high (by omega) (by omega))).elim

private theorem zeros_header (m : Memory) {a x : Word} (far : Clear [(x, 1)] a 24) :
    Zeros (storeLE 1 (storeLE 8 (storeLE 8 (storeLE 8 m a 0#64) (a + 8#64) 0#64)
      (a + 16#64) 0#64) x 1#64) a 24 := fun i lt => by
  have mark : Changes [(x, 1)] (storeLE 8 (storeLE 8 (storeLE 8 m a 0#64) (a + 8#64) 0#64)
      (a + 16#64) 0#64) (storeLE 1 (storeLE 8 (storeLE 8 (storeLE 8 m a 0#64) (a + 8#64) 0#64)
      (a + 16#64) 0#64) x 1#64) := fun y gap => by
    have away : 1 ≤ (y - x).toNat := gap (x, 1) (List.mem_singleton_self _)
    exact ite_eq_right (by omega)
  exact (mark.byte far lt).trans (zeros_three _ _ i lt)

private theorem flag_read (m : Memory) (a : Word) : readLE (storeLE 1 m a 1#64) a 1 = 1#64 := by
  simp [readLE, storeLE]

/-- The function up to the head of the loop over the inputs. -/
theorem leads_entry (site : InitSite p lib H r cell tx coins b outs m)
    (codes : Linked p CoreInitRV64.image m) (hasher : Linked p hasherImage m)
    (cover : lib.Covers (CoreSha.library p)) (inverses : Inverses p m) :
    Leads p lib ⟨coreRV64InitDataBase, r, m⟩ fun t =>
      t.pc = coreRV64InitDataBase + 236#64 ∧
        Changes [(r 2 - 128#64, 128), (r 10 + 264#64, 25), (r 12, 24)] m t.mem ∧
          Zeros t.mem (r 12) 24 ∧ InitFrame p lib H r cell b tx coins outs t.mem ∧
            readLE t.mem (r 10 + 280#64) 8 = b + BitVec.ofNat 64 (40 * coins.length) ∧
            InitSaved r (readLE m cell 8) t.mem ∧
              t.regs 2 = r 2 - 128#64 ∧ t.regs 9 = r 10 ∧
              t.regs 10 = BitVec.ofNat 64 coins.length ∧ t.regs 12 = b + 8#64 ∧
              t.regs 14 = 0#64 ∧ t.regs 15 = readLE m (r 11) 8 + 80#64 ∧ t.regs 16 = 28#64 ∧
              t.regs 17 = 63#64 ∧ t.regs 18 = 0#64 ∧ t.regs 19 = r 11 ∧ t.regs 20 = cell ∧
              t.regs 21 = 0#64 ∧ Keeps [3, 4, 25, 26, 27] t.regs r := by
  have ⟨host, link, stack, stackTaken, data, dataTaken, fresh, object, fit, header, headerTaken,
    first, last, capacity, count, spent, scripts, amounts, unforced, gaps⟩ := site
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, fns, null⟩ := host
  have code' := codes .initData
  have old0 := read_fresh fresh 264 8 (by omega)
  have old1 := read_fresh fresh 272 8 (by omega)
  have old2 := read_fresh fresh 280 8 (by omega)
  have flag := read_fresh fresh 288 1 (by omega)
  obtain ⟨_, start, begins, ends, room, rows⟩ := object.inputs
  obtain ⟨⟨inShown, inFixed, inValue⟩, ⟨outShown, outFixed, outValue⟩, _⟩ := inverses.words
  have some : 0 < coins.length := count ▸ fit.some
  have many : 48 * coins.length ≤ largeLimit := count ▸ fit.many
  have limit : largeLimit = 268435456 := rfl
  rw [← count] at ends room
  obtain ⟨stackData, rest⟩ := List.pairwise_cons.mp gaps
  obtain ⟨dataRest, rest⟩ := List.pairwise_cons.mp rest
  obtain ⟨headerRest, _⟩ := List.pairwise_cons.mp rest
  have sd : Apart (r 2 - 65536#64, 65536) (r 10, 296) := stackData _ (.head _)
  have sh : Apart (r 2 - 65536#64, 65536) (r 12, 24) := stackData _ (.tail _ (.head _))
  have dh : Apart (r 10, 296) (r 12, 24) := dataRest _ (.head _)
  have u13 := unforced
  -- The facts about the memory at the entry, which the steps would move on.
  have atEntry : Linked p CoreInitRV64.image m ∧ Linked p hasherImage m ∧ Inverses p m :=
    ⟨codes, hasher, inverses⟩
  obtain ⟨txShown, txFixed⟩ := object.object
  rv_run code' 154 236
  rv_run code' 154 236
  rv_run code' 154 236
  rv_run code' 154 236
  have differ : b ≠ b + BitVec.ofNat 64 (40 * coins.length) := fun same => by
    have := congrArg (fun x => (x - b).toNat) same
    have small : 40 * coins.length < 2 ^ 64 := by omega
    rw [BitVec.sub_self, BitVec.add_comm, BitVec.add_sub_cancel, toNat_small small] at this
    exact absurd this (show (0#64).toNat ≠ 40 * coins.length by rw [BitVec.toNat_zero]; omega)
  refine leads_branch (fun yes => ?_) fun no => ?_
  · exact (differ yes).elim
  · rv_run code' 154 236
    simp only [add_sub_cancel_word,
      count_rows (k := 5) (i := 14757395258967641293) (n := coins.length) (by decide) (by omega),
      count_rows (k := 13) (i := 5675921253449092805) (n := coins.length) (by decide) (by omega),
      ite_true]
    have nonzero : BitVec.ofNat 64 coins.length ≠ 0#64 := fun zero => by
      have small : coins.length < 2 ^ 64 := by omega
      have := congrArg BitVec.toNat zero
      rw [toNat_small small, BitVec.toNat_zero] at this
      omega
    rv_run code' 154 236
    refine leads_branch (fun yes => (nonzero yes).elim) fun _ => ?_
    rv_run code' 154 236
    refine .done ?_
    dsimp only
    generalize mem : storeLE 1 _ (r 10 + 288#64) 1#64 = M
    have ready : readLE M (r 10 + 288#64) 1 = 1#64 := mem ▸ flag_read _ _
    have zeros : Zeros M (r 12) 24 := mem ▸ zeros_header _ (by region)
    have changes : Changes [(r 2 - 128#64, 128), (r 10 + 264#64, 25), (r 12, 24)] m M := by
      rw [← mem]
      region
    have saved : InitSaved r (readLE m cell 8) M := by
      rw [← mem]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
    have first' : readLE M (r 10 + 264#64) 8 = b := by
      rw [← mem]
      rv_fact
    have last' : readLE M (r 10 + 272#64) 8 = b + BitVec.ofNat 64 (40 * coins.length) := by
      rw [← mem]
      rv_fact
    have room' : readLE M (r 10 + 280#64) 8 = b + BitVec.ofNat 64 (40 * coins.length) := by
      rw [← mem]
      rv_fact
    clear mem
    have own : ∀ g ∈ [(r 2 - 128#64, 128), (r 10 + 264#64, 25), (r 12, 24)],
        H.Owned m g.1 g.2 := by
      intro g member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · have part := stackTaken.field 65408 128 (by omega)
        rwa [show r 2 - 65536#64 + BitVec.ofNat 64 65408 = r 2 - 128#64 by
          rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
          rfl] at part
      · exact dataTaken.field 264 25 (by omega)
      · exact headerTaken
    have frozen : Frozen p m M := by
      refine Frozen.changes changes fun g member => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact Owned.write (by region : Owned p.readable p.writable 16 (r 2 - 128#64, 128))
      · exact Owned.write (by region : Owned p.readable p.writable 8 (r 10 + 264#64, 25))
      · exact header.write
    have offOutputs : ∀ g ∈ [(r 2 - 128#64, 128), (r 10 + 264#64, 25), (r 12, 24)],
        ∀ q ∈ outputRanges b outs, Apart g q := by
      intro g member q inside
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact (stackData q (.tail _ (.tail _ inside))).mono
          (show Part (r 2 - 128#64, 128) (r 2 - 65536#64, 65536) by region)
      · exact (dataRest q (.tail _ inside)).mono
          (show Part (r 10 + 264#64, 25) (r 10, 296) by region)
      · exact headerRest q inside
    have outputs := spent.across changes own offOutputs
    have taken := (Heap.same changes own).1
    have records : outs.length = coins.length := by
      have := congrArg List.length scripts
      rwa [List.length_map, List.length_map] at this
    have amounts' : ∀ j, ∀ lt : j < coins.length,
        readLE M (b + BitVec.ofNat 64 (40 * j)) 8 = coins[j].output.value.toBitVec := by
      intro j lt
      refine (changes.read fun g member => ?_).trans (amounts j lt)
      have small : 40 * outs.length ≤ largeLimit := spent.small
      have word : Part (b + BitVec.ofNat 64 (40 * j), 8) (b, 40 * outs.length) :=
        part_slice (by omega)
      exact ((offOutputs g member _ (.head _)).mono_right word).reads
    have apart' : ((r 2 - 65536#64, 65536) :: (r 10, 296) :: outputRanges b outs).Pairwise
        Apart :=
      gaps.sublist (.cons_cons _ (.cons_cons _ (.cons _ (List.Sublist.refl _))))
    have frame : InitFrame p lib H r cell b tx coins outs M :=
      ⟨site.host.frozen frozen, atEntry.1.frozen frozen, atEntry.2.1.frozen frozen, cover,
        atEntry.2.2.frozen frozen, stack, fun i lt => taken.symm ▸ stackTaken i lt, data,
        fun i lt => taken.symm ▸ dataTaken i lt, site.object.frozen frozen, fit, ready, first',
        last',
        count, outputs, scripts, amounts', apart'⟩
    refine ⟨rfl, changes, zeros, frame, room', saved,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | rv_keeps | rv_fact

/-- The function restores the saved registers and returns. -/
theorem leads_exit (host : Host p lib cell mem) (codes : Linked p CoreInitRV64.image mem)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 65536#64, 65536))
    (saved : InitSaved r (readLE mem cell 8) mem) (u2 : u 2 = r 2 - 128#64) (u20 : u 20 = cell)
    (others : Keeps [3, 4, 25, 26, 27] u r) :
    Leads p lib ⟨coreRV64InitDataBase + 378#64, u, mem⟩ fun t =>
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ (∀ j ∈ CoreSha.saved, t.regs j = r j) ∧ t.mem = mem := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, fns, null⟩ := host
  obtain ⟨canary, s8, s7, s6, s5, s4, s3, s2, s1, s0, ra⟩ := saved
  have code' := codes .initData
  rv_run code'
  rv_run code'
  refine .done ?_
  dsimp only
  refine ⟨Symbolic.even_target _ link, by rv_fact, fun j member => ?_, rfl⟩
  simp only [CoreSha.saved, List.mem_cons, List.not_mem_nil, or_false] at member
  have three := others 3 (by decide)
  have four := others 4 (by decide)
  have n25 := others 25 (by decide)
  have n26 := others 26 (by decide)
  have n27 := others 27 (by decide)
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> rv_fact

end BtcLean.Impl.ISA.RV64.Chain

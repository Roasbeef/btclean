import BtcLean.Impl.ISA.BlockImages.CoreInitAMD64
import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.RV64.Chain.Slices
import BtcLean.Impl.ISA.X86.Chain.Scripts.Init.Frame

/-!
  # The entry and the exit of `Init` on x86-64

  The function saves its registers and the guard of the stack, moves the vector
  of the spent outputs into the data object and counts the inputs. At the end it
  restores the registers.

  Checked claims:
  * `leads_entry`: from the entry to the head of the loop over the inputs, the
    memory meets `InitFrame` and the registers hold what the loop needs.
  * `leads_exit`: the function restores every saved register and returns.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (OutputsAt outputRanges TxAt TxFit part_slice)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs b : Word}
  {m mem : Memory} {r u : Nat → Word} {f g : Flags} {tx : Tx} {coins : List Coin}
  {outs : List (List UInt8 × Word)}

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

/-- The words that the function keeps on its stack. `guard` is the value of the
guard of the stack. -/
abbrev InitSaved (r : Nat → Word) (guard : Word) (m : Memory) : Prop :=
  readLE m (r 4 - 64#64) 8 = guard ∧ readLE m (r 4 - 48#64) 8 = r 3 ∧
    readLE m (r 4 - 40#64) 8 = r 5 ∧ readLE m (r 4 - 32#64) 8 = r 12 ∧
      readLE m (r 4 - 24#64) 8 = r 13 ∧ readLE m (r 4 - 16#64) 8 = r 14 ∧
        readLE m (r 4 - 8#64) 8 = r 15

private theorem zeros_three {a : Word} {heap : Memory} (one : readLE heap a 8 = 0#64)
    (two : readLE heap (a + 8#64) 8 = 0#64) (three : readLE heap (a + 16#64) 8 = 0#64) :
    Zeros heap a 24 := by
  intro i lt
  have zero : ∀ (x : Word), readLE heap x 8 = 0#64 → ∀ j < 8, heap (x + BitVec.ofNat 64 j) = 0 := by
    intro x read j small
    have := readLE_byte heap x (w := 8) (i := j) (by omega) small
    rw [read] at this
    simpa [word] using this.symm
  have split : ∀ k, k ≤ i → i < k + 8 → a + BitVec.ofNat 64 i =
      a + BitVec.ofNat 64 k + BitVec.ofNat 64 (i - k) := by
    intro k low high
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  obtain low | mid | high : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ 16 ≤ i := by omega
  · exact zero a one i low
  · rw [split 8 mid.1 (by omega)]
    exact zero _ two _ (by omega)
  · rw [split 16 high (by omega)]
    exact zero _ three _ (by omega)

private theorem flag_read (m : Memory) (a : Word) : readLE (storeLE 1 m a 1#64) a 1 = 1#64 := by
  simp [readLE, storeLE]

set_option maxRecDepth 65536 in
/-- The function up to the head of the loop over the inputs. -/
theorem leads_entry (site : InitSite p lib H fs r tx coins b outs m)
    (codes : Linked p CoreInitAMD64.image m) (hasher : Linked p hasherImage m)
    (cover : lib.Covers (CoreSha.library p)) :
    Leads p lib ⟨coreAMD64InitDataBase, r, f, m, fs⟩ fun t =>
      t.pc = coreAMD64InitDataBase + 361#64 ∧ t.fsBase = fs ∧ Forward t.regs ∧
        Changes [(r 4 - 120#64, 120), (r 7 + 264#64, 25), (r 2, 24)] m t.mem ∧
          Zeros t.mem (r 2) 24 ∧ InitFrame p lib H fs r b tx coins outs t.mem ∧
            readLE t.mem (r 7 + 280#64) 8 = b + BitVec.ofNat 64 (40 * coins.length) ∧
            InitSaved r (readLE m (fs + 40#64) 8) t.mem ∧
              t.regs 0 = readLE m (r 6) 8 + 80#64 ∧ t.regs 1 = b + 8#64 ∧ t.regs 2 = 0#64 ∧
              t.regs 4 = r 4 - 120#64 ∧ t.regs 5 = r 6 ∧
              t.regs 6 = BitVec.ofNat 64 coins.length ∧ t.regs 12 = r 7 ∧ t.regs 13 = 0#64 ∧
              (t.regs 15).setWidth 8 = 0#8 := by
  have code' := codes .initData
  have atEntry : Linked p CoreInitAMD64.image m ∧ Linked p hasherImage m := ⟨codes, hasher⟩
  have ⟨host, link, df, stack, top, stackTaken, data, dataTaken, fresh, object, fit, header,
    headerTaken, first, last, capacity, count, spent, scripts, amounts, unforced, gaps⟩ := site
  have ⟨guard, guardFixed, keep, fns, null⟩ := host
  have vin : Shown (reads p) 8 (r 6, 24) := object.inputs.header.shown
  have vinFixed : Fixed (writes p) (r 6, 24) := object.inputs.header.fixed
  obtain ⟨_, start, begins, ends, room, rows⟩ := object.inputs
  have some : 0 < coins.length := count ▸ fit.some
  have many : 48 * coins.length ≤ largeLimit := count ▸ fit.many
  have limit : largeLimit = 268435456 := rfl
  rw [← count] at ends room
  have old0 := read_fresh fresh 264 8 (by omega)
  have old1 := read_fresh fresh 272 8 (by omega)
  have old2 := read_fresh fresh 280 8 (by omega)
  have flag := read_fresh fresh 288 1 (by omega)
  obtain ⟨stackData, rest⟩ := List.pairwise_cons.mp gaps
  obtain ⟨dataRest, rest⟩ := List.pairwise_cons.mp rest
  obtain ⟨headerRest, _⟩ := List.pairwise_cons.mp rest
  have sd : Apart (r 4 - 65544#64, 65552) (r 7, 296) := stackData _ (.head _)
  have sh : Apart (r 4 - 65544#64, 65552) (r 2, 24) := stackData _ (.tail _ (.head _))
  have dh : Apart (r 7, 296) (r 2, 24) := dataRest _ (.head _)
  x_run code' 169 190 279 361
  x_run code' 169 190 279 361
  x_run code' 169 190 279 361
  x_run code' 169 190 279 361
  have differ : b + BitVec.ofNat 64 (40 * coins.length) ≠ b := fun same => by
    have := congrArg (fun x => (x - b).toNat) same
    have small : 40 * coins.length < 2 ^ 64 := by omega
    rw [BitVec.sub_self, BitVec.add_comm, BitVec.add_sub_cancel, toNat_small small] at this
    exact absurd this (show 40 * coins.length ≠ (0#64).toNat by rw [BitVec.toNat_zero]; omega)
  x_run code' 169 190 279 361
  refine leads_branch (fun yes => (differ yes).elim) fun _ => ?_
  x_run code' 169 190 279 361
  simp only [RV64.Chain.add_sub_cancel_word,
    RV64.Chain.count_rows (k := 5) (i := 14757395258967641293) (n := coins.length) (by decide)
      (by omega),
    RV64.Chain.count_rows (k := 13) (i := 5675921253449092805) (n := coins.length) (by decide)
      (by omega),
    ite_true]
  x_run code' 169 190 279 361
  x_run code' 169 190 279 361
  have nonzero : BitVec.ofNat 64 coins.length ≠ 0#64 := fun zero => by
    have small : coins.length < 2 ^ 64 := by omega
    have := congrArg BitVec.toNat zero
    rw [toNat_small small, BitVec.toNat_zero] at this
    omega
  refine leads_branch (fun yes => (nonzero yes).elim) fun _ => ?_
  have force : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (r 1))) = 0#8 := by
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_setWidth_of_le _ (by decide)]
    exact unforced
  x_run code' 169 190 279 361
  refine leads_branch (fun _ => ?_) fun no => absurd force no
  x_run code' 169 190 279 361
  refine .done ?_
  dsimp only
  generalize mem : storeLE 1 _ (r 7 + 288#64) 1#64 = M
  have ready : readLE M (r 7 + 288#64) 1 = 1#64 := mem ▸ flag_read _ _
  have changes : Changes [(r 4 - 120#64, 120), (r 7 + 264#64, 25), (r 2, 24)] m M := by
    rw [← mem]
    region
  have saved : InitSaved r (readLE m (fs + 40#64) 8) M := by
    rw [← mem]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> x_fact
  have zeros : Zeros M (r 2) 24 := by
    refine zeros_three ?_ ?_ ?_
    all_goals
      rw [← mem]
      x_fact
  have first' : readLE M (r 7 + 264#64) 8 = b := by
    rw [← mem]
    x_fact
  have last' : readLE M (r 7 + 272#64) 8 = b + BitVec.ofNat 64 (40 * coins.length) := by
    rw [← mem]
    x_fact
  have room' : readLE M (r 7 + 280#64) 8 = b + BitVec.ofNat 64 (40 * coins.length) := by
    rw [← mem]
    x_fact
  clear mem
  have own : ∀ g ∈ [(r 4 - 120#64, 120), (r 7 + 264#64, 25), (r 2, 24)],
      H.Owned m g.1 g.2 := by
    intro g member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · have part := stackTaken.field 65424 120 (by omega)
      rwa [show r 4 - 65544#64 + BitVec.ofNat 64 65424 = r 4 - 120#64 by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
        rfl] at part
    · exact dataTaken.field 264 25 (by omega)
    · exact headerTaken
  have frozen : Frozen (user p) m M := by
    refine RV64.Chain.changes_frozen (p := user p) changes fun g member => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact Owned.write (by region : Owned (reads p) (writes p) 8 (r 4 - 120#64, 120))
    · exact Owned.write (by region : Owned (reads p) (writes p) 8 (r 7 + 264#64, 25))
    · exact header.write
  have offOutputs : ∀ g ∈ [(r 4 - 120#64, 120), (r 7 + 264#64, 25), (r 2, 24)],
      ∀ q ∈ outputRanges b outs, Apart g q := by
    intro g member q inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact (stackData q (.tail _ (.tail _ inside))).mono
        (show Part (r 4 - 120#64, 120) (r 4 - 65544#64, 65552) by region)
    · exact (dataRest q (.tail _ inside)).mono
        (show Part (r 7 + 264#64, 25) (r 7, 296) by region)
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
  have apart' : ((r 4 - 65544#64, 65552) :: (r 7, 296) :: outputRanges b outs).Pairwise
      Apart :=
    gaps.sublist (.cons_cons _ (.cons_cons _ (.cons _ (List.Sublist.refl _))))
  have frame : InitFrame p lib H fs r b tx coins outs M :=
    ⟨site.host, atEntry.1.frozen frozen, atEntry.2.frozen frozen, cover, stack,
      fun i lt => taken.symm ▸ stackTaken i lt, data, fun i lt => taken.symm ▸ dataTaken i lt,
      site.object.frozen frozen, fit, ready, first', last', count, outputs, scripts, amounts',
      apart'⟩
  refine ⟨rfl, rfl, by x_fact, changes, zeros, frame, room', saved, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  all_goals first | x_keeps | x_fact

set_option maxRecDepth 65536 in
/-- The function restores the saved registers and returns. -/
theorem leads_exit (host : Host p lib fs) (codes : Linked p CoreInitAMD64.image mem)
    (link : Canonical (readLE mem (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 65544#64, 65544))
    (top : Shown (reads p) 8 (r 4, 8)) (words : InitSaved r (readLE mem (fs + 40#64) 8) mem)
    (df : Forward u) (u4 : u 4 = r 4 - 120#64) :
    Leads p lib ⟨coreAMD64InitDataBase + 539#64, u, g, mem, fs⟩ fun t =>
      t.pc = readLE mem (r 4) 8 ∧ t.regs 4 = r 4 + 8#64 ∧ Keeps saved t.regs r ∧
        t.fsBase = fs ∧ Forward t.regs ∧ t.mem = mem := by
  have ⟨guard, guardFixed, keep, fns, null⟩ := host
  obtain ⟨canary, s3, s5, s12, s13, s14, s15⟩ := words
  have code' := codes .initData
  x_run code'
  x_run code'
  refine .done ?_
  dsimp only
  exact ⟨rfl, by x_fact, by x_keeps, rfl, by x_fact, rfl⟩

end BtcLean.Impl.ISA.X86.Chain

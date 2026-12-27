import BtcLean.Impl.ISA.RV64.FetchAllRun

/-!
  # The complete run of btcd's fetchPrevOuts on RV64

  NewEngine calls fetchPrevOuts when the caller passes no cached hashes and the
  input spends a witness program. The function asks the caller's fetcher for
  the output of every input.

  Checked claims:
  * The function returns a new table with one pointer for each input. The
    pointers lead to the outputs that the fetcher finds.
  * It changes only its spill slots and the heap.
-/

namespace BtcLean.Impl.ISA.RV64.FetchAll

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {tx itab obj method : Word}
  {D e fee most : Nat} {I : Word → Prop} {s : State} {answer : OutPoint → Option TxOut}
  {outs : List TxOut}

/-- The heap that the function may take for `n` inputs: the table, and the
allocations of the fetcher. -/
def fetchCost (H : GoHeap) (fee n : Nat) : Nat := H.charge (8 * n) + n * fee

/-- The return of fetchPrevOuts to the caller of the state `s`. -/
structure Fetched (p : Permissions) (H : GoHeap) (D : Nat) (I : Word → Prop)
    (outs : List TxOut) (most cost : Nat) (s t : State) : Prop where
  /-- The control state. -/
  back : Back s t
  /-- The table is a new object. -/
  own : GoLocals.Fresh p H ⟨s.regs 2, D, 32⟩ I s.mem t.mem [(t.regs 10, 8 * outs.length)]
  /-- It is aligned. -/
  lined : (t.regs 10).toNat % 8 = 0
  /-- The length and the capacity of the table. -/
  size : t.regs 11 = word outs.length ∧ t.regs 12 = word outs.length
  /-- The table holds the outputs. No object that the caller had before the call lies there. -/
  rows : SpentTable (fun x => Lent p H ⟨s.regs 2, D, 32⟩ t.mem x ∧ Unowned H I s.mem x) t.mem
    (t.regs 10) outs most
  /-- The function changes only its spill slots and the heap. -/
  effect : GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 24)] cost s.mem t.mem

/-- The function fetches the outputs that the inputs spend. -/
theorem fetchRun (given : Given p lib H I s.mem e fee most tx itab obj method answer outs)
    (makes : MakesRows p lib H e)
    (hops : Linked p I s.mem (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline))
    (make : Linked p I s.mem (btcdRV64MakeSliceBase, btcdRV64MakeSlice))
    (type : Constant p I s.mem rowType) (pc : s.pc = fetch)
    (frame : GoFrame p H ⟨s.regs 2, D, 32⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : e + 144 ≤ D)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (r10 : s.regs 10 = tx) (r11 : s.regs 11 = itab)
    (r12 : s.regs 12 = obj) (room : fetchCost H fee outs.length ≤ H.room s.mem) :
    Served p lib (Fetched p H D I outs most (fetchCost H fee outs.length) s) s := by
  have size := given.size
  have few := given.whole.inputs
  have count : readLE s.mem (tx + 16) 8 = word outs.length := by
    rw [size, TxRead.count, word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
    rfl
  unfold fetchCost at room ⊢
  have base : GoLocals writerAssert p H ⟨s.regs 2, D, 32⟩ (s.regs 27) I s.mem s.mem [(8, 24)] [] 0
      s.mem := ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  have reads : DataAccess p.readable (tx + 16) 8 := ⟨SigHashes.lined_word (k := 16)
    given.whole.lined.header rfl, (given.whole.spans.header.field 16 8 (by decide)).mono
      fun _ h => h.1⟩
  have number (m : Memory) (f : GoFrame p H ⟨s.regs 2 - word 144, D - 144, 176⟩ (s.regs 27) I
      s.mem m) : readLE m (tx + 16) 8 = word outs.length :=
    (given.whole.field f 16 (by decide) (by decide)).2.trans count
  have rowsAt : DataAccess p.readable (tx + 8) 8 := ⟨SigHashes.lined_word (k := 8)
    given.whole.lined.header rfl, (given.whole.spans.header.field 8 8 (by decide)).mono
      fun _ h => h.1⟩
  refine .block (fetchEnter given.code base (by omega) pc rfl rfl rfl r10 r11 r12 given.some.1
    ⟨reads, number⟩) fun t ⟨ht, t1, t10, t11, t12⟩ => ?_
  refine table ht hops make type makes (by omega) t1 (by decide) t10 t11 t12 (by omega)
    (of_decide_eq_true rfl) (by omega) fun t q t10 lined own ht => ?_
  rw [Nat.zero_add] at ht
  refine .block (fetchTable given.code ht.restart t10
    ⟨rowsAt, fun m f => (given.whole.field f 8 (by decide) (by decide)).2⟩ ⟨reads, number⟩)
    fun u ⟨hu, regs⟩ => ?_
  have at_ : AtFetch p H (s.regs 2 - word 144) (s.regs 27) (D - 144) I s.mem s.mem (s.regs 1) tx
      itab obj q outs most (H.charge (8 * outs.length)) 0 u := by
    refine ⟨by rw [count]; exact ht.follow hu, by rwa [count], fun r mem => ?_, .none⟩
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨object, free⟩ := own _ (List.mem_singleton_self _)
    exact ⟨object.after hu.locals.effect.grown, free⟩
  refine (fetchTurns given (by omega) lined at_ (Nat.zero_le _) (by simpa using room)).bind
    fun v ⟨hv, regs, own, rows⟩ => ?_
  rw [Nat.sub_zero] at hv
  refine Served.block (fetchDone given.code hv regs count.symm even)
    fun w ⟨⟨wpc, w2, w27⟩, same, w10, w11, w12⟩ => .done ?_
  have effect : GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 24)]
      (H.charge (8 * outs.length) + outs.length * fee) s.mem v.mem :=
    ((hv.locals.forget (l' := []) (List.forall_mem_nil _)).higher (k := 144)
      (a := ⟨s.regs 2, D, 32⟩) (area := [(8, 24)]) (l := []) frame (by dsimp only; omega)).effect
  obtain ⟨object, free⟩ := own _ (List.mem_singleton_self _)
  have object : GoOwned p H ⟨s.regs 2, D, 32⟩ I q (8 * outs.length) v.mem :=
    object.higher (a := ⟨s.regs 2, D, 32⟩) (k := 144) frame (by change 144 ≤ D; omega)
  rw [count] at w11 w12
  refine ⟨⟨wpc, w2.trans (BitVec.sub_add_cancel _ _), w27⟩, fun r mem => ?_, by rwa [w10],
    ⟨w11, w12⟩, ?_, by rwa [same]⟩
  · obtain rfl := List.mem_singleton.mp mem
    rw [w10, same]
    exact ⟨object, free⟩
  rw [w10, same]
  refine rows.table (Nat.le_refl _) (fun x mem => ⟨mem.1.higher (a := ⟨s.regs 2, D, 32⟩)
    (k := 144) frame (by change 144 ≤ D; omega), mem.2.2⟩) ⟨object.read.1, fun i hi =>
      ⟨⟨object.read.2 i hi, object.safe.2 i hi, object.off.2 i hi⟩, .inr (free i hi)⟩⟩

end BtcLean.Impl.ISA.RV64.FetchAll

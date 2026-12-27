import BtcLean.Impl.ISA.X86.FetchAllRun

/-!
  # The complete run of btcd's fetchPrevOuts on x86-64

  NewEngine calls fetchPrevOuts when the caller passes no cached hashes and the
  input spends a witness program. The function asks the caller's fetcher for
  the output of every input.

  Checked claims:
  * The function returns a new table with one pointer for each input. The
    pointers lead to the outputs that the fetcher finds.
  * It changes only its spill slots and the heap.
-/

namespace BtcLean.Impl.ISA.X86.FetchAll

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot
open BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {S g link tx itab obj method : Word}
  {D e fee most : Nat} {I : Word → Prop} {s : State} {answer : OutPoint → Option TxOut}
  {outs : List TxOut}

/-- The heap that the function may take for `n` inputs: the table, and the
allocations of the fetcher. -/
def fetchCost (H : GoHeap) (fee n : Nat) : Nat := H.charge (8 * n) + n * fee

/-- The return of fetchPrevOuts to the caller with the stack pointer `S`. -/
structure Fetched (p : Permissions) (H : GoHeap) (S g link : Word) (D : Nat) (I : Word → Prop)
    (outs : List TxOut) (most cost : Nat) (s t : State) : Prop where
  /-- The control state. -/
  run : Runs link S g t
  /-- The table is a new object. -/
  own : GoLocals.Fresh p H ⟨S, D, 24⟩ I s.mem t.mem [(t.regs 0, 8 * outs.length)]
  /-- The table is aligned. -/
  lined : (t.regs 0).toNat % 8 = 0
  /-- The length and the capacity of the table. -/
  size : t.regs 3 = word outs.length ∧ t.regs 1 = word outs.length
  /-- The table holds the outputs. No object that the caller had before the call lies there. -/
  rows : SpentTable (fun x => Lent p H ⟨S, D, 24⟩ t.mem x ∧ Unowned H I s.mem x) t.mem (t.regs 0)
    outs most
  /-- The function changes only its spill slots and the heap. -/
  effect : GoEffect p writerAssert H S [(S, 24)] cost s.mem t.mem

/-- The function fetches the outputs that the inputs spend. -/
theorem fetchRun (given : Given p lib H I s.mem e fee most tx itab obj method answer outs)
    (makes : Slices p lib H e)
    (make : Linked p I s.mem (btcdAMD64MakeSliceBase, btcdAMD64MakeSlice))
    (type : Constant p I s.mem (GoElement.outputPointer.base, GoElement.outputPointer.image))
    (call : Calls fetch link S g s) (frame : GoFrame p H ⟨S, D, 24⟩ g I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : 8 + e + 144 ≤ D)
    (r0 : s.regs 0 = tx) (r3 : s.regs 3 = itab) (r1 : s.regs 1 = obj)
    (room : fetchCost H fee outs.length ≤ H.room s.mem) :
    Served p lib (Fetched p H S g link D I outs most (fetchCost H fee outs.length) s) s := by
  have user := given.user
  have size := given.size
  have few := given.whole.inputs
  have count : readLE s.mem (tx + 16) 8 = word outs.length := by
    rw [size]
    exact (congrArg (readLE s.mem · 8) (BitVec.add_assoc tx 8 8).symm).trans
      (Wire.Tx.count_word _)
  unfold fetchCost at room ⊢
  have base : GoLocals writerAssert p H ⟨S, D, 24⟩ g I s.mem s.mem [(0, 24)] [] 0 s.mem :=
    ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (fetchEnter user given.code base (by omega) call r0 r3 r1 given.some
    (given.whole.spans.header.field 16 8 (by decide)) count) fun t ⟨ht, t0, t3, t1⟩ => ?_
  refine slice ht make .outputPointer type makes (by omega) t0 t3 t1 (by omega)
    (of_decide_eq_true rfl) (by change 0 + H.charge (8 * _) ≤ _; omega)
    fun t q t0 lined own ht => ?_
  change GoLocals.Fresh p H _ I s.mem t.mem [(q, 8 * outs.length)] at own
  change InFetch p H _ g _ I s.mem s.mem _ _ (0 + H.charge (8 * outs.length)) t at ht
  rw [Nat.zero_add] at ht
  refine .block (fetchTable user given.code ht.restart t0
    (given.whole.spans.header.field 8 16 (by decide)) rfl count) fun u ⟨hu, regs⟩ => ?_
  have at_ : AtFetch p H (S - word 144) g (D - 144) I s.mem s.mem link tx itab obj q outs most
      (H.charge (8 * outs.length)) 0 u := by
    refine ⟨by rw [count]; exact ht.follow hu, by rwa [count], fun r mem => ?_, .none⟩
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨object, free⟩ := own _ (List.mem_singleton_self _)
    exact ⟨object.after hu.locals.effect.grown, free⟩
  refine (fetchTurns given (by omega) at_ (Nat.zero_le _) (by simpa using room)).bind
    fun v ⟨hv, regs, own, rows⟩ => ?_
  rw [Nat.sub_zero] at hv
  have value : (word outs.length).toNat = outs.length := Nat.mod_eq_of_lt (by omega)
  refine Served.block (fetchDone user given.code hv regs (by rw [count, value])
    call.canonical) fun w ⟨run, same, w0, w3, w1⟩ => .done ?_
  rw [BitVec.sub_add_cancel] at run
  have effect : GoEffect p writerAssert H S [(S, 24)]
      (H.charge (8 * outs.length) + outs.length * fee) s.mem v.mem := by
    simpa [GoLocals.parts, word] using
      (closed (k := 144) (area := [(0, 24)]) hv.locals frame (by omega)).effect
  obtain ⟨object, free⟩ := own _ (List.mem_singleton_self _)
  have object : GoOwned p H ⟨S, D, 24⟩ I q (8 * outs.length) v.mem :=
    object.higher (a := ⟨S, D, 24⟩) (k := 144) frame (by change 144 ≤ D; omega)
  rw [count] at w3 w1
  refine ⟨run, fun r mem => ?_, by rw [w0]; exact lined (Nat.mul_mod_right 8 _), ⟨w3, w1⟩, ?_,
    by rwa [same]⟩
  · obtain rfl := List.mem_singleton.mp mem
    rw [w0, same]
    exact ⟨object, free⟩
  rw [w0, same]
  refine rows.table (Nat.le_refl _) (fun x mem => ⟨mem.1.higher (a := ⟨S, D, 24⟩) (k := 144) frame
    (by change 144 ≤ D; omega), mem.2.2⟩) ⟨object.read.1, fun i hi => ⟨⟨object.read.2 i hi,
      object.safe.2 i hi, object.off.2 i hi⟩, .inr (free i hi)⟩⟩

end BtcLean.Impl.ISA.X86.FetchAll

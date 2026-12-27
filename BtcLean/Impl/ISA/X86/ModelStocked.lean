import BtcLean.Impl.ISA.X86.EngineArguments
import BtcLean.Impl.ISA.X86.EngineWitnessCode
import BtcLean.Impl.ISA.X86.ModelEngine
import BtcLean.Impl.ISA.X86.ModelNative
import BtcLean.Impl.ISA.X86.ModelTaprootMemory

/-!
  # The example memory with a witness before NewEngine runs on x86-64

  The caller of NewEngine has the witness of the selected input and the cached hashes of the
  transaction. Both lie above the stack. The caller also relies on these bytes. It can pass a
  fetcher for spent outputs, and then the outputs and more hashes lie there as well.

  Checked claims:
  * The linked program, the scripts and the transaction are still there.
  * NewEngine gets the witness, the hashes and the amount.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend.TxFixture (BodyAt Held Loader Misses Slice)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned Sized)
open BtcLean.Impl.ISA.Tokenizer (word LiveTables)
open BtcLean.Impl.ISA.WitnessFixture (Above Installed Room things)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)
open BtcLean.Script (SpendContext)

/-- The arguments of the caller for spent outputs: none, or a fetcher for these outputs and the
amount of the signed input. -/
abbrev Given := Option (List TxOut × Word)

/-- The bytes behind the fetcher. The output script has `size` bytes. -/
def Given.parts (given : Given) (body : TxBody) (size : Word) : List Segment :=
  given.elim [] fun one => coined body one.1 one.2 size

/-- The first memory with the witness of the input `i`. -/
def stocked (body : TxBody) (i : Nat) (input : TxIn) (sig pk : List UInt8)
    (items : List (List UInt8)) (given : Given) : Memory :=
  Segment.loadWith (Segment.loadWith (start body i input sig pk)
    (WitnessFixture.parts ledge body items)) (given.parts body (word pk.length))

/-- What the caller relies on: the bytes of the example and the memory above the stack. -/
def Relied (x : Word) : Prop := live x ∨ 0x7e0000000000 ≤ x.toNat

/-- The registers of the caller. It passes the amount and a pointer to the cached hashes. For a
caller without cached hashes this pointer is nil. -/
def asking (flags : Script.Flags) (i : Nat) (pk : List UInt8) (amount : Word)
    (cache : Word := WitnessFixture.cache ledge) (j : Nat) : Word :=
  if j = 10 then cache else if j = 11 then amount else registers flags i pk j

variable {body : TxBody} {i n k : Nat} {input : TxIn} {sig pk : List UInt8} {a b x v base : Word}
  {items : List (List UInt8)} {flags : Script.Flags} {ctx : SpendContext} {amount : Word}
  {text : Array (BitVec 8)} {access : Prop} {given : Given} {cache : Word}

/-- These bytes are in use from the start. -/
theorem relied_busy (h : Relied x) : Busy 0 x := by
  rcases h with old | high
  · exact busy_live old
  refine ⟨.inr (by omega), fun mine => ?_⟩
  have := records mine
  omega

/-- NewEngine keeps the bytes of the example. -/
theorem lasting_relied (h : Lasting live old x) : Lasting Relied old x := ⟨.inl h.1, h.2⟩

/-- NewEngine keeps the bytes above the stack. -/
theorem relied_high (high : 0x7e0000000000 ≤ x.toNat) : Lasting Relied old x := by
  refine ⟨.inr high, ?_⟩
  have := x.isLt
  rw [BitVec.toNat_sub, show old.toNat = 0x7d0000000000 from rfl]
  omega

/-- What NewEngine keeps lies below the arena or above the stack. -/
theorem relied_place (h : Lasting Relied old x) :
    (x.toNat < 0x4000000 ∨ 0x7e0000000000 ≤ x.toNat) ∧ ¬arena.Record x := by
  obtain ⟨old' | high, away⟩ := h
  · exact (lasting_low ⟨old', away⟩).imp_left .inl
  refine ⟨.inr high, fun mine => ?_⟩
  have := records mine
  omega

/-- A range of these bytes misses the arena and the stack. -/
theorem relied_apart (alive : Span Relied a n) (away : DisjointRead old 296 a n)
    (high : 0x4000000 ≤ b.toNat) (fits : b.toNat + k ≤ 0x7e0000000000) :
    DisjointRead b k a n := by
  intro j hj
  have := (relied_place ⟨alive.2 j hj, away j hj⟩).1
  rw [BitVec.toNat_sub]
  omega

/-- The parts for spent outputs change only the two arguments for the fetcher, and bytes behind
the cached hashes. -/
theorem stocked_outside (r : Room ledge items) (away : x.toNat < 0x7d00000000d0 ∨
      0x7d00000000e0 ≤ x.toNat ∧ x.toNat < 0x7e0008000060 ∨ 0x7e0008010000 ≤ x.toNat) :
    stocked body i input sig pk items given x =
      Segment.loadWith (start body i input sig pk) (WitnessFixture.parts ledge body items) x := by
  cases given with
  | none => rfl
  | some one => exact coined_outside r away

/-- The witness and its hashes are there. -/
theorem stocked_witness (r : Room ledge items) :
    Installed ledge body items (stocked body i input sig pk items given) := by
  cases given with
  | none => exact WitnessFixture.installed r
  | some one => exact coined_witness r (WitnessFixture.installed r)

/-- Below the arguments of NewEngine for the fetcher, the witness changes only one slice. -/
theorem stocked_same (r : Room ledge items) (few : x.toNat < 0x7d00000000d0)
    (away : x.toNat < 0x4040 ∨ 0x4058 ≤ x.toNat) :
    stocked body i input sig pk items given x = start body i input sig pk x :=
  (stocked_outside r (.inl few)).trans
    (WitnessFixture.outside r (few.trans (by decide)) away)

/-- A read below these arguments and outside this slice. -/
theorem stocked_read (r : Room ledge items) (few : a.toNat + n ≤ 0x7d00000000d0)
    (away : a.toNat + n ≤ 0x4040 ∨ 0x4058 ≤ a.toNat) :
    readLE (stocked body i input sig pk items given) a n = readLE (start body i input sig pk) a n :=
  Spans.keep (P := fun x : Word => x.toNat < 0x7d00000000d0 ∧ (x.toNat < 0x4040 ∨ 0x4058 ≤ x.toNat))
    (fun _ h => stocked_same r h.1 h.2) (interval (by omega) fun x lo hi => by omega)

/-- A linked symbol. -/
theorem stocked_symbol (r : Room ledge items)
    (root : Span (fun x => permissions.readable x ∧ Rooted x) base text.size)
    (h : Loaded live old (start body i input sig pk) base text access) :
    Loaded Relied old (stocked body i input sig pk items given) base text access :=
  ⟨fun j lt => (stocked_same r (by have := (root.2 j lt).2.2.1; omega)
      (.inr (by have := (root.2 j lt).2.1; omega))).trans (h.1 j lt), h.2.1,
    h.2.2.1.mono fun _ => .inl, h.2.2.2⟩

/-- The tables of the opcodes. -/
theorem stocked_tables (l : Fits body i input sig pk) (r : Room ledge items) :
    LiveTables (stocked body i input sig pk items given) btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase := by
  obtain ⟨slot, rows⟩ := tables l
  have at_ : btcdAMD64OpcodesBase.toNat < 2 ^ 32 ∧ 0x4058 ≤ btcdAMD64OpcodesBase.toNat ∧
      btcdAMD64SuccessBase.toNat < 2 ^ 32 ∧ 0x4058 ≤ btcdAMD64SuccessBase.toNat := by decide
  refine ⟨(stocked_read r (by decide) (.inr (by decide))).trans slot, fun op => ?_⟩
  obtain ⟨name, width, success⟩ := rows op
  have small := op.toBitVec.isLt
  have row : (Tokenizer.record btcdAMD64OpcodesBase op).toNat =
      btcdAMD64OpcodesBase.toNat + op.toBitVec.toNat * 32 := by
    simp only [Tokenizer.record, BitVec.toNat_add, BitVec.toNat_mul, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.reduceToNat]
    omega
  have field : (Tokenizer.record btcdAMD64OpcodesBase op + 24).toNat =
      btcdAMD64OpcodesBase.toNat + op.toBitVec.toNat * 32 + 24 := by
    rw [BitVec.toNat_add, row]
    change (_ + 24) % _ = _
    omega
  have hit : (btcdAMD64SuccessBase + op.toBitVec.zeroExtend 64).toNat =
      btcdAMD64SuccessBase.toNat + op.toBitVec.toNat := by
    rw [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth]
    omega
  exact ⟨(stocked_same r (by omega) (.inr (by omega))).trans name,
    (stocked_read r (by omega) (.inr (by omega))).trans width,
    (stocked_same r (by omega) (.inr (by omega))).trans success⟩

/-- A field of the caller outside the slice of the witness. -/
theorem stocked_field (r : Room ledge items)
    (h : Spend.Field (UserSpan permissions.readable) (start body i input sig pk) old a v)
    (few : a.toNat + 8 ≤ 0x7d00000000d0) (away : a.toNat + 8 ≤ 0x4040 ∨ 0x4058 ≤ a.toNat) :
    Spend.Field (UserSpan permissions.readable) (stocked body i input sig pk items given) old a v :=
  ⟨h.1, h.2.1, (stocked_read r few away).trans h.2.2⟩

/-- The arguments of NewEngine. -/
def stockedEntry (l : Fits body i input sig pk) (r : Room ledge items) :
    Spend.Entry (UserSpan permissions.readable) (stocked body i input sig pk items given) old 0x2000
      (word i) i body.inputs.val.length sig.length where
  slots := 0x1000000
  input := 0x4000
  script := 0xc000
  cap := word sig.length
  valid := l.complete.valid
  fits := l.bounds.inputs.trans_lt (by decide)
  index := rfl
  size := stocked_field r (entry l).size (by decide) (.inl (by decide))
  data := stocked_field r (entry l).data (by decide) (.inl (by decide))
  slot := by
    obtain ⟨eq, low⟩ := slot_at (l.complete.valid.le.trans l.bounds.inputs)
    have few := l.complete.valid.le.trans l.bounds.inputs
    have pos : ((0x1000000 : Word) + (word i <<< 3)).toNat = 0x1000000 + 8 * i := by
      rw [eq, BitVec.toNat_add, word, BitVec.toNat_ofNat]
      change (0x1000000 + _) % _ = _
      omega
    exact stocked_field r (entry l).slot (by rw [pos]; omega) (.inr (by rw [pos]; omega))
  ptr := stocked_field r (entry l).ptr (by decide) (.inl (by decide))
  length := stocked_field r (entry l).length (by decide) (.inl (by decide))
  capacity := stocked_field r (entry l).capacity (by decide) (.inl (by decide))

/-- The witness lies in the inputs. -/
theorem stocked_above (few : items.flatten.length ≤ 2 ^ 40) :
    Above ledge items (Seen permissions (Lasting Relied old)) := fun x lo hi => by
  rw [show ledge.toNat = 0x7e0000000000 from rfl] at lo hi
  exact ⟨show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega, relied_high lo⟩

/-- NewEngine finds the length of the witness. -/
theorem stocked_length (l : Fits body i input sig pk) (r : Room ledge items) :
    (stockedEntry (given := given) l r).WitnessFields Relied items.length where
  length := by
    have low : Low (0x4048 : Word) 8 := .inl (by decide)
    exact ⟨low.read, low.apart (by decide) (by decide),
      (WitnessFixture.slice_at (stocked_witness r)).2.1⟩
  fits := by
    have := r.2.2.1
    omega
  sizeLive := (entry_witness l).sizeLive.mono fun _ => .inl
  dataLive := (entry_witness l).dataLive.mono fun _ => .inl
  slotLive := (entry_witness l).slotLive.mono fun _ => .inl
  lengthLive := (entry_witness l).lengthLive.mono fun _ => .inl

/-- With the witness, the memory still holds the transaction. -/
theorem stocked_posted (l : Fits body i input sig pk) (r : Room ledge items) :
    Spans (Seen permissions (Lasting Relied old)) (stocked body i input sig pk items given) 0x2000 ∧
      Sized (stocked body i input sig pk items given) 0x2000 ∧
      Aligned (stocked body i input sig pk items given) 0x2000 ∧
      Spend.TxRead.body (stocked body i input sig pk items given) 0x2000 = body ∧
        Spend.TxRead.entry (stocked body i input sig pk items given) (0x2000 + 8) i = 0x4000 := by
  classical
  let m : Memory := fun x =>
    if Slice x.toNat then start body i input sig pk x else stocked body i input sig pk items given x
  have load : Loader m body i input sig pk segments := { l with
    kept := fun x h => by
      refine Eq.trans ?_ (l.kept x h)
      change (if _ then _ else _) = _
      split
      · rfl
      rename_i away
      unfold Spend.TxFixture.Region at h
      unfold Slice at away
      exact stocked_same r (by omega) (by omega) }
  have seen : BodyAt m 0x2000 i body := load.complete
  have small : (body.inputs.val[i]'seen.valid).scriptSig.code.val.length ≤ 10000 := by
    rw [(List.getElem?_eq_some_iff.mp l.selected).choose_spec, l.script]
    exact l.sigSmall
  have here {a : Word} {n : Nat} (low : Low a n) :
      Span (Seen permissions (Lasting Relied old)) a n :=
    low.held.mono fun _ h => ⟨h.1, lasting_relied h.2⟩
  obtain ⟨spans, lined, full, same, -, row⟩ := seen.sliced
    (P := Seen permissions (Lasting Relied old)) (heap := stocked body i input sig pk items given)
    small
    (fun x away => (ite_eq_right away).symm) (by unfold Misses; decide) (by decide)
    (here (.inl (by decide))) fun x h => by
      unfold Held at h
      have low : Low x 1 := by unfold Low; omega
      simpa using (here low).2 0 (by decide)
  exact ⟨spans, ⟨full, by rw [same]; exact l.bounds.short⟩, lined, same, row⟩

/-- The witness of the example has at most 4,000,000 items. -/
theorem stocked_few (r : Room ledge items) :
    (things ledge items items.length).length ≤ 4000000 := by
  rw [WitnessFixture.things_length]
  exact r.2.2.1

/-- NewEngine gets the witness, the hashes and the amount. -/
theorem stocked_arguments (l : Fits ctx.tx.body i input sig pk) (r : Room ledge items)
    (few : items.flatten.length ≤ 2 ^ 40) (index : ctx.index = i)
    (same : ctx.tx.inputWitness i = items) (value : UInt64.ofBitVec amount = ctx.amount) :
    WitnessArguments permissions (Lasting Relied old)
      (stocked ctx.tx.body i input sig pk items given) (asking flags i pk amount cache) ctx ledge
      (things ledge items items.length) items.length where
  slice := by
    rw [WitnessFixture.things_length, index]
    change RV64.NewEngine.SliceAt _ (Spend.TxRead.entry _ (0x2000 + 8) i + 64) _ _ _
    rw [(stocked_posted l r).2.2.2.2]
    exact WitnessFixture.slice_at (stocked_witness r)
  witness := WitnessFixture.witnessed r (stocked_witness r) (stocked_above few)
  small := (stocked_few r).trans_lt (by decide)
  same := by rw [index, same, WitnessFixture.things_bytes]
  amount := value

/-- NewEngine gets the cached hashes. -/
theorem stocked_hashes (r : Room ledge items) (few : items.flatten.length ≤ 2 ^ 40) (ver : Nat) :
    HashArguments permissions (Lasting Relied old)
      (stocked ctx.tx.body i input sig pk items given) (asking flags i pk amount) ctx ver where
  present := by
    change WitnessFixture.cache ledge ≠ 0
    decide
  hashes _ := WitnessFixture.cached_hashes r (stocked_witness r) (stocked_above few)

end BtcLean.Impl.ISA.X86.Model

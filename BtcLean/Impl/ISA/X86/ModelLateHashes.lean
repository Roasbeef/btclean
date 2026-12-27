import BtcLean.Impl.ISA.X86.EngineLateCaller
import BtcLean.Impl.ISA.X86.ModelEngineNative
import BtcLean.Impl.ISA.X86.ModelFetcher
import BtcLean.Impl.ISA.X86.ModelLateServices
import BtcLean.Impl.ISA.X86.ModelWriters

/-!
  # A caller of btcd without cached hashes in the example on x86-64

  In the example memory the caller can also pass a nil pointer for the cached
  hashes. It then passes a fetcher, and NewEngine computes the hashes with the
  linked code. The fetcher of the example returns the same record for every
  outpoint, so the transaction has one input. It can have any outputs that fit.

  Checked claims:
  * The memory and the library of the example meet every premise about such a
    caller.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.KeyFixture (Around record table)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.SigHashes (OutputAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Room)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)
open BtcLean.Impl.ISA.X86.Taproot
open BtcLean.Serialize

set_option maxRecDepth 65536

variable {body : TxBody} {i depth room : Nat} {input : TxIn} {sig pk : List UInt8}
  {items : List (List UInt8)} {flags : Script.Flags} {amount : Word} {f : Flags} {out : TxOut}

/-- The longest message that NewEngine hashes in the example. All outputs together are shorter. -/
def lateLimit : Nat := 2 ^ 22

/-- The caller passes a fetcher for one spent output. -/
abbrev lateGiven (out : TxOut) : Given := some ([out], out.value.toBitVec)

private theorem hashes_sub : ∀ t ∈ SigHashes.texts, t ∈ code := by
  unfold SigHashes.texts
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [code, caching, native, keySpend, OpCheckSig.texts, HashDriver.texts, Wire.texts,
      Wire.lendTexts, Wire.tagTexts]

/-- What NewEngine relies on contains the record of the spent output. -/
private theorem around : Around ledge (Seen permissions (Lasting Relied old)) := fun x lo hi => by
  rw [show ledge.toNat = 0x7e0000000000 from rfl] at lo hi
  exact ⟨show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega, relied_high (by omega)⟩

/-- The object of the fetcher is the record of the spent output. -/
theorem stocked_record (l : Fits body i input sig pk) (r : Room ledge items)
    (right : out.scriptPubKey.code.val = pk) :
    OutputAt (Seen permissions (Lasting Relied old))
      (stocked body i input sig pk items (lateGiven out)) (record ledge) out lateLimit := by
  have long := l.pkSmall
  have there := coined_installed (m := Segment.loadWith (start body i input sig pk)
    (WitnessFixture.parts ledge body items)) (body := body) (outs := [out])
    (amount := out.value.toBitVec) (size := word pk.length) r
  have held : ISA.Taproot.SpentAt (Seen permissions (Lasting Relied old))
      (stocked body i input sig pk items (lateGiven out)) (record ledge) out lateLimit := by
    refine KeyFixture.spent_at (script := 0x9000) r (by rw [right]; exact there) around ?_
      (fun j lt => ?_) ?_
    · rw [right]
      exact (Low.held (a := 0x9000) (.inl ⟨by decide, by change 0x9000 + _ ≤ _; omega⟩)).mono
        fun _ h => ⟨h.1, lasting_relied h.2⟩
    · simp only [right] at lt ⊢
      have at_ : ((0x9000 : Word) + word j).toNat = 0x9000 + j := by
        rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
        change (0x9000 + _) % _ = _
        omega
      exact ((stocked_same r (by omega) (by omega)).trans (ite_eq_left (by omega))).trans
        (Spend.SplitFixture.lockingWith l.front j lt)
    · rw [right, lateLimit]
      omega
  exact ⟨held, held.room⟩

/-- The code and the services of newTxSigHashes. -/
theorem stocked_tools (l : Fits body i input sig pk) (r : Room ledge items) {given : Given} :
    SigHashes.BodyTools permissions (Services.loopLibrary arena) heap (Lasting Relied old)
      (stocked body i input sig pk items given) costs.stack (fare lateLimit) lateLimit := by
  have runtime := (Services.loop_services (p := permissions) usable costs.stack).guarded
  have signing := runtime.signing (Lasting Relied old) (stocked body i input sig pk items given)
  have kept (x : Word) (h : Rooted x) := stocked_root (body := body) (i := i) (input := input)
    (sig := sig) (pk := pk) (given := given) r h
  have sub : ∀ x, Rooted x → Lasting Relied old x := fun x h => (kept x h).1
  have same := fun x h => (kept x h).2
  have text {t : Word × Array (BitVec 8)} (mem : t ∈ code) :
      Linked permissions (Lasting Relied old) (stocked body i input sig pk items given) t :=
    (linked_root l mem).steady kept
  have const {t : Word × Array (BitVec 8)} (mem : t ∈ data) :
      Constant permissions (Lasting Relied old) (stocked body i input sig pk items given) t :=
    (constant_root l mem).steady kept
  have small : lateLimit < 2 ^ 58 := by decide
  exact {
    tools := {
      user := user
      texts := fun t mem => text (hashes_sub t mem)
      constants := by
        simp only [SigHashes.constants, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
          implies_true, and_true]
        exact ⟨const (by simp [data, descriptors]), const (by simp [data, keyConstants])⟩
      makes := signing.makes .buffer
      writers := (writers_run l small).widen sub same
      sums := (writes_run l small (by decide) (by decide)).widen sub same
      amounts := (amounts_run l small (by decide) (by decide)).widen sub same
      sha := runtime.sums.deeper le_rfl (by decide)
      short := by decide }
    code := text (by simp [code, caching])
    compares := ⟨text (by simp [code, OpCheckSig.texts]), text (by simp [code, OpCheckSig.texts])⟩
    type := const (by simp [data, descriptors, SigHashes.hashesType])
    makes := (Services.makes_hashes usable).guarded }

/-- The example has the supplies for a caller without cached hashes. -/
theorem stocked_supplies (l : Fits body i input sig pk) (r : Room ledge items)
    (single : body.inputs.val.length = 1) (right : out.scriptPubKey.code.val = pk) :
    HashSupplies permissions (Services.loopLibrary arena) heap (Lasting Relied old)
      (stocked body i input sig pk items (lateGiven out)) costs.stack (fare lateLimit) lateLimit
      0x2000 (table ledge) (record ledge) Services.fetchAt (fun _ => some out) [out] := by
  obtain ⟨spans, sized, aligned, same, -⟩ := stocked_posted (given := lateGiven out) l r
  have tools := stocked_tools l r (given := lateGiven out)
  have signing := (Services.loop_services (p := permissions) usable costs.stack).guarded.signing
    (Lasting Relied old) (stocked body i input sig pk items (lateGiven out))
  have quiet := ((loop_image_root l).steady fun _ h =>
    stocked_root (given := lateGiven out) r h).signing.opcodes
  have text {t : Word × Array (BitVec 8)} (mem : t ∈ code) := (linked_root l mem).steady fun _ h =>
    stocked_root (given := lateGiven out) r h
  have const {t : Word × Array (BitVec 8)} (mem : t ∈ data) := (constant_root l mem).steady
    fun _ h => stocked_root (given := lateGiven out) r h
  have there := coined_installed (m := Segment.loadWith (start body i input sig pk)
    (WitnessFixture.parts ledge body items)) (body := body) (outs := [out])
    (amount := out.value.toBitVec) (size := word pk.length) r
  obtain ⟨one, eq⟩ := List.length_eq_one_iff.mp single
  have short := l.pkSmall
  exact {
    given := {
      user := user
      code := text (by simp [code, caching])
      barrier := ⟨quiet.barrier, quiet.off⟩
      whole := ⟨spans, sized.full, sized.short.trans (by decide)⟩
      some := by decide
      slot := ⟨interval (by decide) fun x lo hi =>
        around x (Nat.le_trans (by decide) lo) (hi.trans_le (by decide)),
        KeyFixture.method_at there, by decide⟩
      fetches := Services.fetches_record (stocked_record l r right)
      found := by rw [same, eq]; rfl }
    slices := signing.slices
    make := text (by simp [code, Wire.lendTexts])
    type := const (by simp [data, OpCheckSig.tables, GoElement.base, GoElement.image])
    tools := tools
    engine := text (by simp [code, engine])
    lined := aligned
    outputs := by
      have := TxLimits.outputs_size body.outputs.val
      have := l.bounds.outputs
      have := l.bounds.locking
      rw [same, lateLimit]
      omega
    points := by
      rw [SigHashes.points, same, eq]
      change ((Codec.encode one.prevout.txid ++ Codec.encode one.prevout.vout) ++ []).length ≤ _
      have : (Codec.encode one.prevout.vout).length = 4 := rfl
      simp only [List.append_nil, List.length_append, Bytes.encode_length, this]
      decide
    numbers := by
      rw [SigHashes.numbers, same, eq]
      change (Codec.encode one.sequence ++ []).length ≤ _
      have : (Codec.encode one.sequence).length = 4 := rfl
      simp only [List.append_nil, this]
      decide
    amounts := by
      change (Codec.encode out.value ++ []).length ≤ _
      have : (Codec.encode out.value).length = 8 := rfl
      simp only [List.append_nil, this]
      decide
    scripts := by
      change (encodeCountedList out.scriptPubKey.code ++ []).length ≤ _
      have := CompactSize.encode_length_le (UInt64.ofNat out.scriptPubKey.code.val.length)
      rw [← right] at short
      simp only [List.append_nil, encodeCountedList, Packed.encodeElems_uint8, List.length_append,
        lateLimit]
      omega }

/-- The heap that NewEngine takes in the example for the spent output and the hashes. -/
theorem late_budget {n : Nat} (few : n ≤ 2 ^ 17) :
    lateCost heap (fare lateLimit) 1 n ≤ 9 * 10 ^ 12 := by
  have a := charge_le (8 * 1)
  have b := charge_le 256
  have c := charge_le 40
  have outs : n * fare lateLimit ≤ 2 ^ 17 * fare lateLimit := Nat.mul_le_mul_right _ few
  have cost : fare lateLimit = 33587236 := by decide
  unfold lateCost FetchAll.fetchCost SigHashes.fullCost SigHashes.baseCost SigHashes.extraCost
    SigHashes.prevsCost SigHashes.seqsCost SigHashes.outputsCost
  generalize heap.charge (8 * 1) = x, heap.charge 256 = y, heap.charge 40 = z,
    fare lateLimit = fee at *
  omega

/-- The example meets every premise about a caller without cached hashes. -/
theorem stocked_late (l : Fits body i input sig pk) (r : Room ledge items)
    (single : body.inputs.val.length = 1) (right : out.scriptPubKey.code.val = pk)
    (deep : 1296 ≤ depth) (small : depth ≤ 2 ^ 40)
    (rich : 9 * 10 ^ 12 + room ≤ 8 * (0xf1fff800000 - 6081)) :
    HashesLate permissions (Services.loopLibrary arena) Relied (Lasting Relied old) respond heap
      (seat depth) room (stocked body i input sig pk items (lateGiven out))
      (asking flags i pk amount 0) f old 0 [out] costs.stack (fare lateLimit) lateLimit
      Services.fetchAt fun _ => some out where
  nil := rfl
  supplies := by
    obtain ⟨one, two⟩ := coined_fetcher (m := Segment.loadWith (start body i input sig pk)
      (WitnessFixture.parts ledge body items)) (body := body) (outs := [out])
      (amount := out.value.toBitVec) (size := word pk.length) r
    have h := stocked_supplies l r single right
    rw [← one, ← two] at h
    exact h
  deep := ⟨deep, by decide⟩
  top := le_rfl
  later vm pair main alt s w via rest same := by
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, count, cached⟩ :=
      stacks_place (stocked_used l r) via fun _ => relied_busy
    obtain ⟨range, cached⟩ := rest_place rest count cached
    have held : Span (Lasting Relied old) (thread + 16) 8 :=
      guard_held.mono fun _ => lasting_relied
    refine ⟨kept_arrival small range.1 ((TxRead.Spans.keep same held).trans (stocked_guard l r))
      held fun x mine => ⟨(relied_place mine).1.imp_right .inr, (relied_place mine).2⟩, ?_⟩
    have outputs : TxRead.count (stocked body i input sig pk items (lateGiven out))
        (asking flags i pk amount 0 7 + 32) = body.outputs.val.length := by
      obtain ⟨-, -, -, eq, -⟩ := stocked_posted (given := lateGiven out) l r
      have := TxRead.body_outputs (m := stocked body i input sig pk items (lateGiven out))
        (base := 0x2000)
      rw [eq] at this
      exact this.symm
    have cost := late_budget l.bounds.outputs
    have all : 9 * 10 ^ 12 + room ≤ 8 * (0xf1fff800000 - arena.used w.mem) := by
      have := range.2
      omega
    rw [outputs, heap, GoHeap.guarded_room cached, ← heap]
    exact (Nat.add_le_add_right cost room).trans all

end BtcLean.Impl.ISA.X86.Model

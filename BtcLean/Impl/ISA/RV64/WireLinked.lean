import BtcLean.Impl.ISA.InSlice
import BtcLean.Impl.ISA.RV64.TxOutRun
import BtcLean.Impl.ISA.RV64.VarBytesRun
import BtcLean.Impl.ISA.RV64.WireRuns

/-!
  # The linked code of the two writers of the BIP143 hash on RV64

  WriteVarBytes and WriteTxOut run as machine code. Only the digest, the pool
  of buffers and the allocator belong to the library.

  Checked claims:
  * The linked code of both writers gives the facts that the BIP143 hash needs.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth d fee cost : Nat}
  {I K : Word → Prop} {first m : Memory}

namespace Wire

/-- Linked code stays linked for a caller with more inputs. -/
private theorem linked_more {t : Word × Array (BitVec 8)} (h : Linked p K first t)
    (sub : ∀ x, K x → I x) (same : ∀ x, K x → m x = first x) : Linked p I m t :=
  ⟨h.1, h.2.1.mono sub, fun i hi => (same _ (h.2.1.2 i hi)).trans (h.2.2 i hi)⟩

/-- The code and the services for a caller with more inputs. -/
theorem Writers.widen (h : Writers p lib H d K first) (sub : ∀ x, K x → I x)
    (same : ∀ x, K x → m x = first x) : Writers p lib H d I m where
  code t mem := linked_more (h.code t mem) sub same
  borrow t mem := linked_more (h.borrow t mem) sub same
  defer t mem := linked_more (h.defer t mem) sub same
  pool := h.pool
  byte := ⟨h.byte.1, h.byte.2.1.mono sub, fun i hi =>
    (same _ (h.byte.2.1.2 i hi)).trans (h.byte.2.2 i hi)⟩
  cell := h.cell.mono fun x mem => ⟨mem.1, sub x mem.2⟩
  writers t mem := linked_more (h.writers t mem) sub same

/-- The addresses of an output record and of its script. -/
private def Record (s : State) (x : Word) : Prop :=
  InSlice (s.regs 14) 32 x ∨
    InSlice (readLE s.mem (s.regs 14 + 8) 8) (TxRead.count s.mem (s.regs 14 + 8)) x

/-- The linked code of both writers gives the facts that their callers need. -/
theorem Writers.runs (needs : Writers p lib H d K first) (calls : ShaWrites p lib H d cost)
    (sha : Linked p K first (btcdRV64ShaWriteBase, btcdRV64ShaWrite)) (deep : d + 344 ≤ depth)
    (price : H.charge 8 ≤ fee) : WireRuns p lib H depth fee K first where
  script I start msg input s sub same enter table sink short _ size cap source clear bytes room :=
    by
    have frame := enter.frame.rebase.protect (J := InSlice (s.regs 13) input.length)
      (fun x mem => InSlice.all source.2.2 mem) fun x mem => InSlice.all source.2.1 mem
    have more := needs.widen (I := fun x => I x ∨ InSlice (s.regs 13) input.length x) (m := s.mem)
      (fun x mem => .inl (sub x mem))
      fun x mem => (enter.frame.same x (sub x mem)).trans (same x mem)
    have sink : GoSink p H _ (fun x => I x ∨ InSlice (s.regs 13) input.length x) _ msg s.mem :=
      { sink with apart := fun x mem => mem.elim (sink.apart x) (InSlice.clear clear) }
    let S : Spot := ⟨s.regs 2, depth, s.regs 27, s.regs 10, s.regs 11, 0, .digest,
      fun x => I x ∨ InSlice (s.regs 13) input.length x, s.mem⟩
    refine (VarBytes.varBytes_run (S := S) ⟨frame, table, sink⟩
      ⟨enter.pc, enter.even, rfl, rfl, rfl, rfl⟩ more
      (.hash rfl (linked_more sha (fun x mem => .inl (sub x mem))
        fun x mem => (enter.frame.same x (sub x mem)).trans (same x mem)) calls) deep rfl size cap
      source.1 ((InSlice.span source.1).mono fun _ => .inr) (size ▸ bytes) (by omega)
      (show _ < 2 ^ 61 by
        have := CompactSize.encode_length_le (UInt64.ofNat input.length)
        rw [List.length_append, List.length_append]
        omega) (by change H.charge 8 + 3 * 0 ≤ H.room s.mem; omega)).bind
      fun t sent => .done ⟨sent.back, sent.ok, ?_, sent.effect.weaken price⟩
    have stream := sent.took
    rwa [Script.Sighash.serializeScriptCode, ← List.append_assoc]
  output I start msg s sub same enter table sink short _ _ even row clear script apart full room :=
    by
    have fields := InSlice.span row.1
    have bytes := InSlice.span script.1
    have frame := enter.frame.rebase.protect (J := Record s)
      (fun x mem => mem.elim (InSlice.all row.2.2) (InSlice.all script.2.2))
      fun x mem => mem.elim (InSlice.all row.2.1) (InSlice.all script.2.1)
    have more := needs.widen (I := fun x => I x ∨ Record s x) (m := s.mem)
      (fun x mem => .inl (sub x mem))
      fun x mem => (enter.frame.same x (sub x mem)).trans (same x mem)
    have sink : GoSink p H _ (fun x => I x ∨ Record s x) _ msg s.mem :=
      { sink with
        apart := fun x mem => mem.elim (sink.apart x)
          fun one => one.elim (InSlice.clear clear) (InSlice.clear apart) }
    have length : (TxRead.slice s.mem (s.regs 14 + 8)).length =
        TxRead.count s.mem (s.regs 14 + 8) := List.length_ofFn
    let S : Spot := ⟨s.regs 2, depth, s.regs 27, s.regs 10, s.regs 11, 0, .digest,
      fun x => I x ∨ Record s x, s.mem⟩
    exact (txOut_run (S := S) ⟨frame, table, sink⟩
      ⟨enter.pc, enter.even, rfl, rfl, rfl, rfl⟩ more
      (.hash rfl (linked_more sha (fun x mem => .inl (sub x mem))
        fun x mem => (enter.frame.same x (sub x mem)).trans (same x mem)) calls) deep rfl
      ⟨row.1.1, fun i hi => ⟨row.1.2 i hi, .inr (.inl (fields.2 i hi))⟩⟩ even
      ⟨script.1.1, fun i hi => ⟨script.1.2 i hi, .inr (.inr (bytes.2 i hi))⟩⟩ full
      (show _ < 2 ^ 61 by
        have := CompactSize.encode_length_le
          (UInt64.ofNat (TxRead.slice s.mem (s.regs 14 + 8)).length)
        have eight : (Codec.encode (TxRead.output s.mem (s.regs 14)).value).length = 8 :=
          encodeBitVecLE_length 8 _
        rw [SerializerOutputs.fields, List.length_append, List.length_append, List.length_append,
          eight]
        change _ + (8 + (CompactSize.encode (UInt64.ofNat
          (TxRead.slice s.mem (s.regs 14 + 8)).length)).length +
            (TxRead.slice s.mem (s.regs 14 + 8)).length) < _
        omega)
      (by change H.charge 8 + 4 * 0 ≤ H.room s.mem; omega)).bind fun t sent =>
        .done ⟨sent.back, sent.ok, sent.took, sent.effect.weaken price⟩

end Wire

end BtcLean.Impl.ISA.RV64

import BtcLean.Impl.ISA.InSlice
import BtcLean.Impl.ISA.X86.TxOutRun
import BtcLean.Impl.ISA.X86.VarBytesRun
import BtcLean.Impl.ISA.X86.WireRuns

/-!
  # The linked code of the two writers of the BIP143 hash on x86-64

  WriteVarBytes and WriteTxOut run as machine code. Only the digest, the pool
  of buffers and the allocator belong to the library.

  Checked claims:
  * The linked code of both writers gives the facts that the BIP143 hash needs.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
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
theorem Writers.widen (h : Writers p lib H d fee K first) (sub : ∀ x, K x → I x)
    (same : ∀ x, K x → m x = first x) : Writers p lib H d fee I m where
  user := h.user
  code t mem := linked_more (h.code t mem) sub same
  calls := h.calls
  outer t mem := linked_more (h.outer t mem) sub same
  pool := h.pool
  slices := h.slices
  byte := ⟨h.byte.1, h.byte.2.1.mono sub, fun i hi =>
    (same _ (h.byte.2.1.2 i hi)).trans (h.byte.2.2 i hi)⟩
  cell := h.cell.mono fun x mem => ⟨mem.1, sub x mem.2⟩
  writers t mem := linked_more (h.writers t mem) sub same

/-- The addresses of an output record and of its script. -/
private def Record (s : State) (x : Word) : Prop :=
  InSlice (s.regs 6) 32 x ∨
    InSlice (readLE s.mem (s.regs 6 + 8) 8) (TxRead.count s.mem (s.regs 6 + 8)) x

/-- The linked code of both writers gives the facts that their callers need. -/
theorem Writers.runs (needs : Writers p lib H d cost K first) (deep : 376 + d ≤ depth)
    (price : H.charge 8 ≤ fee) : WireRuns p lib H depth fee K first where
  script I start msg input s sub same enter table sink short _ size cap source clear bytes room :=
    by
    have frame := enter.frame.rebase.protect (J := InSlice (s.regs 7) input.length)
      (fun x mem => InSlice.all source.2.2 mem) fun x mem => InSlice.all source.2.1 mem
    have more := needs.widen (I := fun x => I x ∨ InSlice (s.regs 7) input.length x) (m := s.mem)
      (fun x mem => .inl (sub x mem))
      fun x mem => (enter.frame.same x (sub x mem)).trans (same x mem)
    have sink : GoSink p H _ (fun x => I x ∨ InSlice (s.regs 7) input.length x) _ msg s.mem :=
      { sink with apart := fun x mem => mem.elim (sink.apart x) (InSlice.clear clear) }
    refine (VarBytes.varBytes_run
      (a := ⟨s.regs 0, s.regs 3, s.regs 7, input.length, s.regs 8, .digest⟩)
      { enter with frame } more.loans more.writers (more.toNeeds.serves rfl) (by omega)
      ⟨table, sink, nofun, nofun⟩ ⟨rfl, rfl, rfl, size, rfl⟩ rfl cap source.1
      ((InSlice.span source.1).mono fun _ => .inr) (size ▸ bytes)
      (show _ < 2 ^ 61 by
        have := count_most (n := input.length) (by omega)
        rw [List.length_append, List.length_append]
        omega) (by omega) (show H.charge 8 + 3 * 0 ≤ _ by omega)).mono
      fun t ⟨back, ok, stream, effect⟩ => ⟨back, ok, ?_, effect.weaken price⟩
    rwa [Script.Sighash.serializeScriptCode, ← List.append_assoc]
  output I start msg s sub same enter table sink short _ _ _ row clear script apart full room := by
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
    have length : (TxRead.slice s.mem (s.regs 6 + 8)).length =
        TxRead.count s.mem (s.regs 6 + 8) := List.length_ofFn
    exact (txOut_run (kind := .digest) { enter with frame } more.loans more.writers
      (more.toNeeds.serves rfl) deep ⟨table, sink, nofun, nofun⟩ ⟨rfl, rfl, rfl⟩
      ⟨row.1.1, fun i hi => ⟨row.1.2 i hi, .inr (.inl (fields.2 i hi))⟩⟩
      ⟨script.1.1, fun i hi => ⟨script.1.2 i hi, .inr (.inr (bytes.2 i hi))⟩⟩ full
      (show _ < 2 ^ 61 by
        have := count_most (n := (TxRead.slice s.mem (s.regs 6 + 8)).length) (by omega)
        have eight : (Codec.encode (TxRead.output s.mem (s.regs 6)).value).length = 8 :=
          encodeBitVecLE_length 8 _
        rw [SerializerOutputs.fields, List.length_append, List.length_append, List.length_append,
          eight]
        change _ + (8 + (CompactSize.encode (UInt64.ofNat
          (TxRead.slice s.mem (s.regs 6 + 8)).length)).length +
            (TxRead.slice s.mem (s.regs 6 + 8)).length) < _
        omega) (by omega) (show H.charge 8 + 4 * 0 ≤ _ by omega)).mono
      fun t ⟨back, ok, stream, effect⟩ => ⟨back, ok, stream, effect.weaken price⟩

end Wire

end BtcLean.Impl.ISA.X86

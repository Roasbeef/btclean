import BtcLean.Impl.ISA.X86.ExecuteCountedFields

/-!
  # Memory preserved at the x86-64 counted opcode branch

  Checked claims:
  * The read and dispatch leave all old stack slots, the script,
    caller links and the protected inputs available at handler entry.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {old data g : Word} {slots size n : Nat} {live : Word → Prop} {heap : Memory}
    {s t : State} {pk : List UInt8}
variable {u w : State} {bytes sig rest : List UInt8} {pos start cap count : Nat}
  {bp ra pair alt script sigCap index ordinal : Word} {token : Script.Token}

variable {byte : UInt8}

/-- The checked read and the dispatch path preserve the stack,
the remaining script, the protected bytes and the control fields. -/
theorem Handler.countedFields
    (handler : Handler (nopStoresAt (nopInspect u.mem (child old)) (child old) vm (count + 1))
      (child old) fs vm g byte w)
    (ready : PushReady live m old fs vm main bp ra g data index bytes pos capacity.toNat
      d ordinal (word count) t)
    (path : ReadOpcode p t (child old) vm data bytes pos capacity.toNat ⟨byte, []⟩ rest
      ordinal (word count) u)
    (step : (⟨byte, []⟩ : Script.Token).byteSize = 1)
    (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (image : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data capacity bytes)
    (space : PushSpace p (child old) vm main data bytes.length 0 1003)
    (free : StackClear live old) (gap : DisjointRead (child old) 440 vm 440)
    (keep : Preserved live old 296 m u.mem) (depth : d ≤ 1000) :
    AtCounted live m old fs vm main bp ra g data index bytes pos capacity.toNat d count
      ordinal byte t u w := by
  obtain ⟨saved, err⟩ := path.savedAfter ready.saved gap
  obtain ⟨fields, before, head, _⟩ := path.readContext gap ready.context ready.header
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, mem⟩ := id handler
  change w.mem = nopOutputAt u.mem (child old) vm (count + 1) at mem
  have kept : Preserved live old 296 m w.mem := by
    rw [mem]
    exact nopOutputAt_kept _ free keep engine
  have prior (off k : Nat) (fits : off + k ≤ 24 * d) :
      readLE w.mem (main + word off) k = readLE t.mem (main + word off) k := by
    have low := space.frame.flip.field off k (by omega)
    have obj := space.away.flip.field off k (by omega)
    rw [mem]
    exact (nopOutputAt_read _ (fun i hi => le_trans (by decide) (low i hi))
      (obj.storeField 376 8 (by decide)) _).trans
        (path.kept low (obj.storeField 176 88 (by decide)))
  have links : SavedCalls w.mem (child old) vm bp ra := by
    apply saved.keep
    intro off fits
    have low : DisjointRead (child old) 152 (child old + 368) 72 := by
      simpa using (show DisjointRead (child old + 0#64) 152 (child old + 368) 72 from
        DisjointRead.atOffsets _ (by decide))
    have frame := (gap.flip.field 368 72 (by decide)).field off 8 fits
    rw [mem]
    exact nopOutputAt_read _ (low.field off 8 fits) (frame.storeField 376 8 (by decide)) _
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, input, cur, idx, _⟩ := path
  have field (off : Word) (k : Nat) (fits : off.toNat + k ≤ 440)
      (cnt : ∀ i : Fin k, 8 ≤ (off + word i.val - 376).toNat) :
      readLE w.mem (vm + off) k = readLE u.mem (vm + off) k := by
    have outside : DisjointRead (child old) 440 (vm + off) k := by
      simpa using gap.field off.toNat k fits
    rw [mem]
    exact nopOutputAt_read _ (fun i hi => le_trans (by decide) (outside i hi))
      (DisjointRead.atOffsets vm cnt) _
  refine ⟨handler, ?_, before.trans ?_, ⟨⟨?_, ?_, ?_, ?_⟩, image.afterTables ctx.outside kept, ?_,
    ?_, (env.after kept).disabled⟩, ?_, ?_, ?_, ?_, ?_, prior, links, kept⟩
  · simp (disch := decide) only [PushContext, field]
    exact fields
  · simp (disch := decide) only [PushControl, field, and_self]
  · exact (field 176 8 (by decide) (by decide)).trans input.view.basePtr
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using input.view.size
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc, step] using input.view.cursor
  · exact fun i hi => (kept.byte ctx.backing ctx.outside.1 hi).trans (ctx.contents i hi)
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using input.capacity
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using input.clear
  · exact (field 256 8 (by decide) (by decide)).trans (err.trans ready.err)
  · rw [field _ _ (by decide) (by decide), cur]
  · rw [field _ _ (by decide) (by decide), idx]
  · rw [mem]
    exact (nopOutputAt_links _ gap _).1
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, field] at head ⊢
  exact head

end BtcLean.Impl.ISA.X86.Execute

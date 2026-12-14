import BtcLean.Impl.ISA.RV64.ExecuteParserCall

/-!
  # The live words at the RV64 signature parser entry

  Checked claims:
  * The seven spill slots contain the actual incoming argument words.
  * The parser, constructor and original handler links survive both
    the spills and the initialization loop.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

/-- Both three-word slices and the engine are saved in ABI order. -/
def ParserSaved (m : Memory) (sp : Word) (r : Nat → Word) : Prop :=
  readLE m (sp + 184) 8 = r 10 ∧
  readLE m (sp + 192) 8 = r 11 ∧
  readLE m (sp + 200) 8 = r 12 ∧
  readLE m (sp + 208) 8 = r 13 ∧
  readLE m (sp + 216) 8 = r 14 ∧
  readLE m (sp + 224) 8 = r 15 ∧
  readLE m (sp + 232) 8 = r 16

/-- The initialized parser frame retains the seven argument words and
the two stack links. -/
theorem parserSpills_saved (m : Memory) (sp : Word) (r : Nat → Word) :
    let heap := clearReceiver (parserSpills m sp r) sp 14
    ParserSaved heap sp r ∧ readLE heap (sp + 0) 8 = r 1 ∧
      readLE heap (sp + 176) 8 = readLE m (sp + 176) 8 := by
  have saved := parserClear_framed (parserSpills m sp r) sp 14 (by decide)
  unfold Framed at saved
  simp (disch := exact DisjointRead.atOffsets _ (by decide)) only [ParserSaved, saved]
  simp (disch := decide) only [parserSpills, DisjointRead.read_field, Scan.read_eight, and_self]

/-- The parser's checked calls preserve the seven arguments and the
saved link in the caller's frame. -/
theorem callValueParser (mapped :
    Mapped btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier m)
    (ex : TextAccess p btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)
    (safe : DisjointRead sp 240 btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)
    (write : Span p.writable sp 240) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 176) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat) :
    CheckedArrives p ⟨btcdRV64ParseBaseSigVerifierBase, r, m⟩ (fun t =>
      t.pc = btcdRV64ParseBaseSigAndPubkeyBase ∧
      t.regs 1 = btcdRV64ParseBaseSigVerifierBase + 134 ∧
      t.regs 2 = sp ∧ VerifierArgs r t.regs ∧ Framed m t.mem sp 240 ∧
      ParserSaved t.mem sp t.regs ∧ readLE t.mem (sp + 0) 8 = r 1 ∧
      readLE t.mem (sp + 176) 8 = readLE m (sp + 176) 8) := by
  obtain ⟨t, path, pc, top, ptr, ⟨g, vm, a, b, c, tail⟩, mem⟩ :=
    parserEnter mapped ex safe write aligned stack guard room
  have first : Framed m t.mem sp 240 := mem.symm ▸ parserSpills_framed
  obtain ⟨u, trace, call, link, rsp, ⟨tls, eng, x, y, z, args⟩, leave⟩ :=
    parserInvoke (first.mapped safe mapped) ex safe write aligned ptr
  rw [← pc] at trace
  have all : VerifierArgs r u.regs :=
    ⟨tls.trans g, eng.trans vm, x.trans a, y.trans b, z.trans c, tail.trans args⟩
  refine ⟨u, path.trans trace, call, link, rsp.trans top, all, ?_, ?_⟩
  · rw [leave]
    intro addr n h
    exact (parserClear_framed _ _ 14 (by decide) _ _ (h.storeField 64 112 (by decide))).trans
      (first addr n h)
  obtain ⟨_, e, k, n, l, i, j, o⟩ := all
  rw [leave, mem]
  simpa only [ParserSaved, e, k, n, l, i, j, o] using parserSpills_saved m sp r

end BtcLean.Impl.ISA.RV64.Execute

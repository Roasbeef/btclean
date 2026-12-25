import BtcLean.Impl.ISA.X86.EngineWitnessEqualInput

/-!
  # Continuing x86-64 execution after a matching hash

  Checked claims:
  * Both selected unlocking items survive the depth and end tests.
  * The next Step starts at byte 24 with opcode ordinal four, two
    stack elements and three counted operations.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

/-- The new Step is ready to process the last opcode with both
selected unlocking items. No signature result is assumed. -/
def CheckReady (m : Memory) (sig h : List UInt8) (signature key : Script.Token)
    (result out : State) : Prop :=
  CheckedTrace permissions result out ∧
  PushReady live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000 0x9000 1
    (Script.payToPubKeyHashScript h) 24 25 2 4 3 out ∧
  PushItem permissions out.mem (window 2) 0xc000 sig.length 0 sig.length 0 signature ∧
  PushItem permissions out.mem (window 2) 0xc000 sig.length signature.byteSize sig.length 1 key

/-- The actual following script byte in memory is OP_CHECKSIG. -/
theorem CheckReady.nextByte (ready : CheckReady m sig h signature key result out)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) (size : h.length = 20) :
    out.mem (0x9000 + word 24) = 172 := by
  have fit : 24 < (Script.payToPubKeyHashScript h).length := by rw [keyHashLength size]; decide
  rw [ready.2.1.kept.byte ctx.backing ctx.outside.1 fit, ctx.contents 24 fit]
  simp only [keyHashEncoding size, List.getElem_cons_succ]
  rw [List.getElem_append_right (by omega)]
  simp [size]

/-- On a match the two-item depth and remaining byte pass Step's
actual checks. The index advances without another opcode charge. -/
theorem EqualReturns.advanceFramedWith {arg : Word} (run : EqualReturns y result)
    (done : VerifiedEqual m sig h signature key u y left right)
    (hit : Hash160.hash160 key.data = h)
    (fields : CheckInput result.mem (Script.payToPubKeyHashScript h))
    (origin : HashOriginWith m i arg sig h heap) (env : Setup permissions live old m)
    (images : Images permissions live old m) (image : ParserImage permissions live m old 0x6000)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) (size : h.length = 20)
    (last : (Script.payToPubKeyHashScript h).drop 24 = [172]) :
    ∃ out, CheckReady m sig h signature key result out ∧
      PushFrame (child old) (window 0) (window 2) result.mem out.mem := by
  obtain ⟨_, _, _, _, ret, _⟩ := origin
  have clear := (objectsClear ret apart).1
  have away := (Split.callsAt _ _ _ _ _ ret).1
  obtain ⟨_, _, _, _, success⟩ := ret
  have engine := (returnedFrame success).engine
  have access := StepAccess.ofParseInput env images image ctx engine stackClear clear
  have space := PushSpace.ofReturned (.of success) env image ctx away
  obtain ⟨_, _, _, _, _, _, _, value⟩ := done.result.returned
  rw [ite_eq_left hit] at value
  have more : 24 < (Script.payToPubKeyHashScript h).length := by rw [keyHashLength size]; decide
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have tail : Parses ((Script.payToPubKeyHashScript h).drop 24) := by
    rw [last]
    exact (parses_cons _ _).mpr ⟨⟨172, []⟩, [], rfl, parses_nil⟩
  have head := done.main
  have kept := done.kept
  rw [← run.memory] at head kept
  obtain ⟨_, out, trace, entry⟩ := repeatAfter (d := 2) run.pc run.top run.thread.1
    run.thread.2 run.zero.1 run.zero.2 (run.pair.1.trans value.1) fields.input fields.index
    head.2.1 access space.write run.saved (images.method.after kept).1 (images.loop.after kept).1
    images.loop.2.1 fields.context.2.2.2.1 (by decide) more bound
  obtain ⟨_, ready⟩ := entry.restore (d := 1) fields.input head fields.current fields.charge
    access {space with room := by decide} engine stackClear run.saved fields.err kept
    fields.context more tail
  obtain ⟨_, _, _, _, _, _, _, _, mem⟩ := entry
  have length : (word sig.length).toNat = sig.length := by
    have limit := lt_of_le_of_lt src.fits src.limit
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨out, ⟨trace, ready, ?_⟩, ?_⟩
  case refine_2 => rw [mem]; exact PushFrame.again _ _ _ _ _
  have preserve {pos j : Nat} {token : Script.Token} (small : j < 2)
      (item : PushItem permissions y.mem (window 2) 0xc000 sig.length pos sig.length j token) :
      PushItem permissions out.mem (window 2) 0xc000 sig.length pos sig.length j token := by
    have copy := fun h => PushItem.keep (token := token) (pos := pos) (main := window 2)
      (d := j) h src done.kept ready.kept
    rw [length] at copy
    apply copy item
    intro off k fits
    rw [mem, repeatCall, run.memory]
    have link := space.frame.flip.field off k (by omega)
    have pos := space.away.flip.field off k (by omega)
    exact ((link.storeField 376 8 (by decide)).read_store _ _).trans
      ((pos.storeField 160 8 (by decide)).read_store _ _)
  exact ⟨preserve (by decide) done.first, preserve (by decide) done.second⟩

/-- The clear-flags caller reaches the final Step with both original items. -/
theorem EqualReturns.advanceFramed (run : EqualReturns y result)
    (done : VerifiedEqual m sig h signature key u y left right)
    (hit : Hash160.hash160 key.data = h)
    (fields : CheckInput result.mem (Script.payToPubKeyHashScript h))
    (origin : HashOrigin m i sig h heap) (env : Setup permissions live old m)
    (images : Images permissions live old m) (image : ParserImage permissions live m old 0x6000)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) (size : h.length = 20)
    (last : (Script.payToPubKeyHashScript h).drop 24 = [172]) :
    ∃ out, CheckReady m sig h signature key result out ∧
      PushFrame (child old) (window 0) (window 2) result.mem out.mem :=
  EqualReturns.advanceFramedWith run done hit fields origin.clear env images image
    src ctx size last

/-- A matched equality advances to CHECKSIG with the original two stack items. -/
theorem EqualReturns.advance (run : EqualReturns y result)
    (done : VerifiedEqual m sig h signature key u y left right)
    (hit : Hash160.hash160 key.data = h)
    (fields : CheckInput result.mem (Script.payToPubKeyHashScript h))
    (origin : HashOrigin m i sig h heap) (env : Setup permissions live old m)
    (images : Images permissions live old m) (image : ParserImage permissions live m old 0x6000)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) (size : h.length = 20)
    (last : (Script.payToPubKeyHashScript h).drop 24 = [172]) :
    ∃ out, CheckReady m sig h signature key result out := by
  obtain ⟨out, ready, _⟩ := run.advanceFramed done hit fields origin env images image
    src ctx size last
  exact ⟨out, ready⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

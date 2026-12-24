import BtcLean.Impl.ISA.X86.EvalLegacyModeCall
import BtcLean.Impl.ISA.X86.EvalLegacyModeStart
import BtcLean.Impl.ISA.X86.EvalLegacyVersionCall
import BtcLean.Impl.ISA.X86.LegacyHashRecord
import BtcLean.Impl.ISA.X86.LegacyHashRequest

/-!
  # The writer setup of x86-64 legacy signature hashing

  The setup stores the fixed locals, constructs the SHA-256 context and
  writes the version and the input count. It ends at the input loop.

  Checked claims:
  * The fixed locals hold the values that both loops read.
  * The context holds the version and the count of effective inputs.
  * Every slot of the prologue is unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyAny

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Serialize
open WitnessHash
open LegacyHash (AtChoice payMask modeWord baseType countLocal countReady countBP countResume
  modeLocal)
open Core.Legacy (inputCount)
open CoreSha (Service library)
open Core.Sha (Buffered)

set_option maxRecDepth 65536

variable {p : Permissions} {sp script tx dst data : Word} {code : List UInt8} {body : TxBody}
  {i : Nat} {method : UInt8} {s t : State} {m heap : Memory} {post : State → Prop}

/-- The ranges that the setup may change. -/
def setting : List (Word × Nat) :=
  [below, (mainAt, 104), (28#64, 4), (32#64, 8), (40#64, 4), (64#64, 4), (72#64, 8), (140#64, 4)]

/-- The slots stored after the context is constructed. -/
private def late : List (Word × Nat) :=
  [below, (mainAt, 104), (28#64, 4), (32#64, 8), (72#64, 8), (140#64, 4)]

private theorem pay_low (method : UInt8) :
    ((payMask method).truncate 32).zeroExtend 64 = payMask method := by
  unfold payMask
  split <;> decide

private theorem mode_low (method : UInt8) :
    ((modeWord method).truncate 32).zeroExtend 64 = modeWord method := by
  simp [modeWord, resize]

private theorem type_low (method : UInt8) :
    ((baseType method).truncate 32).zeroExtend 64 = baseType method := by
  simp [baseType]

/-- A four-byte load fills only the low half. -/
private theorem half (m : Memory) (a : Word) :
    readLE m a 4 = ((readLE m a 4).truncate 32).zeroExtend 64 := by
  simp only [readLE]
  bv_decide

/-- The input count survives until the loops whether or not it is one. -/
private theorem counted (n : Nat) (few : n < 2 ^ 32)
    (one : Script.Sighash.anyoneCanPay method.toUInt32 = true → n = 1)
    (keep : Changes (spots sp quiet) (countLocal m sp method n) heap) :
    readLE (countReady heap sp method) (sp + 28#64) 4 = word n := by
  by_cases single : Script.Sighash.anyoneCanPay method.toUInt32
  · rw [countReady, ite_eq_left single, one single]
    exact StackReads.four _ _ _
  · rw [countReady, ite_eq_right single]
    refine (keep.read (clearSpot sp _ _ (by decide))).trans ?_
    rw [countLocal, ite_eq_right single]
    exact (StackReads.four _ _ _).trans (LegacyHash.indexLow few)

private theorem ready_changes : Changes (spots sp [(28#64, 4)]) m (countReady m sp method) := by
  unfold countReady
  split
  · exact spotStore (r := (28#64, 4)) (by simp) (by decide) _ _
  · exact Changes.refl

private theorem local_changes (n : Nat) :
    Changes (spots sp [(28#64, 4)]) m (countLocal m sp method n) := by
  unfold countLocal
  split
  · exact Changes.refl
  · exact spotStore (r := (28#64, 4)) (by simp) (by decide) _ _

/-- The setup reaches the input loop with an initialized message. -/
theorem Request.loops (r : Request p sp s script data tx dst code body i method)
    (h : AtChoice p here sp s i method t 171)
    (next : ∀ v, Signing p sp s.fsBase script data tx dst code body i method v.mem →
      Flow sp s.fsBase v.mem script tx 0 (Codec.encode body.version ++
        CompactSize.encode (UInt64.ofNat (inputCount body method.toUInt32))) 324#64 v →
      Changes (spots sp setting) t.mem v.mem → Served p (library p) post v) :
    Served p (library p) post t := by
  have frame : Changes (spots sp [(0#64, 792)]) s.mem t.mem :=
    Changes.framed h.frame (by simp [spots])
  have rd := r.reading.after frame (by decide)
  have obj := r.object.after frame (by decide)
  have env := rd.env
  have own := env.store 0#64 792 (by decide)
  have near := env.load 0#64 792 (by decide)
  rw [BitVec.add_zero] at own near
  have df : t.directionFlag = false := h.path.direction.trans r.direction
  have few := r.object.inputCount
  have valid := r.valid
  have count : inputCount body method.toUInt32 ≤ 2 ^ 15 := by
    unfold inputCount
    split <;> omega
  obtain ⟨index, full, kind, dest, -⟩ := h.slots
  rw [r.typeArg] at full
  rw [r.indexArg] at index
  rw [r.destArg] at dest
  -- the mode local and the cleared context
  obtain ⟨-, a, path1, pc1, tls1, mem1, top1, a15, a14, a3, a13, a5, df1⟩ :=
    LegacyHash.modeSetup (method := method) (f := t.flags) (fs := t.fsBase) env.text.1 env.text.2
      h.top df near own
      ((congrArg (·.zeroExtend 64) kind).trans (type_low method))
      ((congrArg (·.zeroExtend 64) full).trans (by simp))
  rw [show here + 171 = t.pc from h.pc.symm] at path1
  have path1 : CheckedTrace p t a := path1
  have env1 := env.trace path1
  obtain ⟨-, b, path2, pc2, tls2, mem2, top2, b15, b14, b3, b13, b7, b5⟩ :=
    LegacyHash.modeCall (method := method) (f := a.flags) (fs := a.fsBase) env1.text.1 env1.text.2
      top1 a13 a5 (env.store 64#64 4 (by decide)) env.push (by decide)
  rw [← pc1] at path2
  have path2 : CheckedTrace p t b := path1.trans path2
  have call1 : Call .construct sp s.fsBase b.regs (storeLE 4 a.mem (sp + 64) (payMask method))
      (sp + mainAt) 230#64 b :=
    ⟨pc2, tls2.trans (tls1.trans h.tls), mem2, top2, b7, fun _ _ => rfl⟩
  have env2 : Env p sp (storeLE 4 a.mem (sp + 64) (payMask method)) :=
    env1.within (os := [(64#64, 4)]) (spotStore (r := (64#64, 4)) (by simp) (by decide) _ _)
      (by decide)
  refine .code path2 (serveCall call1 (path2.direction.trans df) env2 (by decide) (by decide)
    trivial fun c pt1 effect => ?_)
  have empty : Buffered c.mem (sp + mainAt) [] := by
    have data : Buffered c.mem (b.regs 7) [] := effect
    rwa [b7] at data
  have env3 := env2.within pt1.mem (by decide)
  have cleared : Changes (spots sp [(mainAt, 104), (40#64, 4)]) t.mem a.mem := by
    have one : Changes (spots sp [(mainAt, 104), (40#64, 4)]) t.mem (modeLocal t.mem sp method) :=
      spotStore (r := (40#64, 4)) (by simp) (by decide) _ _
    refine one.trans ?_
    rw [mem1]
    exact fun y gap => repeatWord_outside (gap (sp + mainAt, 104) (by simp [spots]))
  have total1 : Changes (spots sp setting) t.mem c.mem := by
    refine ((StackBlock.spots_mono cleared (by simp [setting])).trans
      (spotStore (r := (64#64, 4)) (by simp [setting]) (by decide) _ _)).trans
      (StackBlock.spots_mono pt1.mem (by simp [setting, quiet]))
  have mode : readLE c.mem (sp + 40#64) 4 = modeWord method := by
    refine (pt1.mem.read (clearSpot sp _ _ (by decide))).trans ?_
    refine (StackReads.skip (sp := sp) (64#64) (40#64) (by decide)).trans ?_
    have keep : Changes (spots sp [(mainAt, 104)]) (modeLocal t.mem sp method) a.mem := by
      rw [mem1]
      exact fun y gap => repeatWord_outside (gap (sp + mainAt, 104) (by simp [spots]))
    exact (keep.read (clearSpot sp _ _ (by decide))).trans
      ((StackReads.four _ _ _).trans (mode_low method))
  have pay : readLE c.mem (sp + 64#64) 4 = payMask method :=
    (pt1.mem.read (clearSpot sp _ _ (by decide))).trans
      ((StackReads.four _ _ _).trans (pay_low method))
  -- the version
  have obj1 := obj.after total1 (by decide)
  have k1 := saved_all.mp pt1.kept
  obtain ⟨c3, c5, -, c13, c14, c15⟩ := k1
  obtain ⟨-, d, path3, pc3, tls3, mem3, top3, d15, d14, d3, d13, d7, d5, d6, d2⟩ :=
    LegacyHash.versionCall (tx := tx) (f := c.flags) (fs := c.fsBase) env3.text.1 env3.text.2
      pt1.top (c13.trans b13) (c15.trans (b15.trans (a15.trans (h.args.1.trans r.txArg))))
      (obj1.header.field 48 4 (by decide)).1 (env.store 140#64 4 (by decide)) env.push (by decide)
  rw [show here + 230 = c.pc from pt1.pc.symm] at path3
  have path3 : CheckedTrace p c d := path3
  have call2 : Call .write sp s.fsBase d.regs
      (storeLE 4 c.mem (sp + 140) (resize false (readLE c.mem (tx + 48) 4)))
      (sp + mainAt) 262#64 d :=
    ⟨pc3, tls3.trans pt1.tls, mem3, top3, d7, fun _ _ => rfl⟩
  have copied : Changes (spots sp [(140#64, 4)]) c.mem
      (storeLE 4 c.mem (sp + 140) (resize false (readLE c.mem (tx + 48) 4))) :=
    spotStore (r := (140#64, 4)) (by simp) (by decide) _ _
  have env4 := env3.within copied (by decide)
  refine .code path3 (serveWrite call2 (path3.direction.trans pt1.direction) env4 (by decide)
    d6 d2 (empty.changes copied (clearSpot sp mainAt 104 (by decide)))
    (SerializerWord.read32 (v := body.version) ?_) (env.load 140#64 4 (by decide))
    (clearSpot sp 140#64 4 (by decide)) (show 0 + 4 < 2 ^ 64 by decide) fun e pt2 data2 => ?_)
  · rw [Btcd.RiscV.readLE_store32]
    exact (narrow _).trans obj1.version
  rw [List.nil_append] at data2
  have env5 := env4.within pt2.mem (by decide)
  have step2 : Changes (spots sp late) c.mem e.mem :=
    (StackBlock.spots_mono copied (by simp [late])).trans
      (StackBlock.spots_mono pt2.mem (by simp [late, quiet]))
  have obj2 := obj1.after step2 (by decide)
  -- the input count
  obtain ⟨e3, e5, -, e13, e14, e15⟩ := saved_all.mp pt2.kept
  obtain ⟨-, x, path4, pc4, tls4, mem4, top4, x15, x14, x3, x13, x7, x5, x6⟩ :=
    LegacyHash.modeCount (tx := tx) (method := method) (body := body) (f := e.flags)
      (fs := e.fsBase) env5.text.1 env5.text.2 (e15.trans d15) pt2.top
      (e5.trans (d5.trans (c5.trans b5))) (obj2.header.head 16 (by decide)).1
      (env.store 28#64 4 (by decide)) env.push (by decide) obj2.inputGap few
  rw [show here + 262 = e.pc from pt2.pc.symm] at path4
  have path4 : CheckedTrace p e x := path4
  have x13 : x.regs 13 = sp + mainAt := x13.trans (e13.trans d13)
  have call3 : Call .count sp s.fsBase x.regs
      (countLocal e.mem sp method (inputCount body method.toUInt32)) (sp + mainAt)
      (countResume method) x :=
    ⟨pc4, tls4.trans pt2.tls, mem4, top4, x7.trans (e13.trans d13), fun _ _ => rfl⟩
  have stored := local_changes (m := e.mem) (sp := sp) (method := method)
    (inputCount body method.toUInt32)
  have env6 := env5.within stored (by decide)
  have nine := CompactSize.encode_length_le (UInt64.ofNat (inputCount body method.toUInt32))
  refine .code path4 (serveCount call3 (path4.direction.trans pt2.direction) env6
    (by unfold countResume; split <;> decide) x6
    (data2.changes stored (clearSpot sp mainAt 104 (by decide))) rfl
    (show 4 + (CompactSize.encode (UInt64.ofNat (inputCount body method.toUInt32))).length <
      2 ^ 64 by omega) fun y pt3 data3 => ?_)
  have env7 := env6.within pt3.mem (by decide)
  have step3 : Changes (spots sp late) e.mem y.mem :=
    (StackBlock.spots_mono stored (by simp [late])).trans
      (StackBlock.spots_mono pt3.mem (by simp [late, quiet]))
  -- the loop registers
  obtain ⟨y3, y5, -, y13, y14, y15⟩ := saved_all.mp pt3.kept
  obtain ⟨-, z, path5, pc5, tls5, mem5, top5, z15, z14, z3, z13⟩ :=
    LegacyHash.modeStart (method := method) (body := body) (i := i) (f := y.flags)
      (fs := y.fsBase) env7.text.1 env7.text.2 pt3.top
      (y14.trans (x14.trans (e14.trans (d14.trans (c14.trans (b14.trans (a14.trans h.args.2)))))))
      (y5.trans x5) valid few own
  rw [show here + countResume method = y.pc from pt3.pc.symm] at path5
  have path5 : CheckedTrace p y z := path5
  have ready : Changes (spots sp [(28#64, 4)]) y.mem (countReady y.mem sp method) := ready_changes
  have ended : Changes (spots sp [(32#64, 8), (72#64, 8)]) (countReady y.mem sp method) z.mem := by
    rw [mem5]
    exact (spotStore (r := (72#64, 8)) (by simp) (by decide) _ _).trans
      (spotStore (r := (32#64, 8)) (by simp) (by decide) _ _)
  have step4 : Changes (spots sp late) y.mem z.mem :=
    (StackBlock.spots_mono ready (by simp [late])).trans
      (StackBlock.spots_mono ended (by simp [late]))
  have steps := (step2.trans step3).trans step4
  have total : Changes (spots sp setting) t.mem z.mem :=
    total1.trans (StackBlock.spots_mono steps (by simp [late, setting]))
  have slots : Locals z.mem sp dst i (inputCount body method.toUInt32) method := by
    have old (o : Word) (gap : ∀ r ∈ setting, ∀ i : Fin 4,
        r.2 ≤ (o + BitVec.ofNat 64 i.val - r.1).toNat) {v : Word}
        (low : (readLE t.mem (sp + o) 4).truncate 32 = v.truncate 32)
        (fit : (v.truncate 32).zeroExtend 64 = v) : readLE z.mem (sp + o) 4 = v := by
      rw [total.read (clearSpot sp o 4 gap), half, low, fit]
    exact {
      index := old 24#64 (by decide) index (LegacyHash.indexLow (by omega))
      count := (ended.read (clearSpot sp _ _ (by decide))).trans
        (counted _ (by omega) (fun one => by simp [inputCount, one]) pt3.mem)
      ptr := by rw [mem5]; exact StackReads.eight _ _ _
      mode := (steps.read (clearSpot sp _ _ (by decide))).trans mode
      full := old 44#64 (by decide) full (by simp)
      dest := (total.read (clearSpot sp _ _ (by decide))).trans dest
      pay := (steps.read (clearSpot sp _ _ (by decide))).trans pay
      kind := old 68#64 (by decide) kind (type_low method)
      row := by
        rw [mem5]
        exact (StackReads.skip (sp := sp) (32#64) (72#64) (by decide)).trans
          (StackReads.eight _ _ _) }
  have data4 : Buffered z.mem (sp + mainAt) _ :=
    (data3.changes ready (clearSpot sp mainAt 104 (by decide))).changes ended
      (clearSpot sp mainAt 104 (by decide))
  refine .code path5 (next z ⟨rd.after total (by decide), obj.after total (by decide), slots, valid⟩
    ⟨⟨pc5, top5, fun _ _ => rfl, tls5.trans pt3.tls, path5.direction.trans pt3.direction,
      .refl⟩, ⟨?_, ?_, z14, ?_⟩, data4⟩ total)
  · exact z3.trans (y3.trans (x3.trans (e3.trans (d3.trans (c3.trans (b3.trans (a3.trans
      (h.refs.1.trans r.scriptArg))))))))
  · exact z13.trans (y13.trans x13)
  · exact z15.trans (y15.trans x15)

end BtcLean.Impl.ISA.X86.Eval.LegacyAny

import BtcLean.Impl.ISA.GoDeeper
import BtcLean.Impl.ISA.RV64.TaprootInput

/-!
  # The call of writeDigestExtensions on RV64

  The last part of the BIP341 message belongs to the BIP342 extension. The
  function passes its options and its buffer to writeDigestExtensions, which
  opens a frame of 64 bytes and tests the extension flag.

  Checked claims:
  * The callee starts with the words of the caller's frame and with room for
    its own calls.
  * It reaches the writes exactly for a script path spend.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize

set_option maxRecDepth 32768

/-- The linked address of writeDigestExtensions. -/
abbrev there : Word := btcdRV64WriteDigestExtensionsBase

/-- The state in writeDigestExtensions, seen from the base of its frame. -/
abbrev Inner := StageIn 344 (lowered 64 area)

/-- The words that the callee saves, and the words of its caller. -/
abbrev passed (o back : Word) (l : Fields) : Fields :=
  (88, 8, o) :: (80, 8, btcdRV64WriterITabBase) :: (0, 8, back) :: Fields.lowered 64 l

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g o q link : Word}
  {depth e fee cost size i most : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8}
  {s : State} {post : State → Prop} {v : Args} {kind : UInt8} {outs : List TxOut}
  {annex : Option (List UInt8)} {ext : Option ScriptPathExtension}

/-- The callee stores a word at the base of its frame. -/
private theorem keepBase {pc w : Word} {r : Nat → Word} {code : Array (BitVec 8)} {base : Word}
    {area : List (Nat × Nat)} {l : Fields} {m : Memory} {post : State → Prop}
    (h : Seat writerAssert p H ⟨sp, depth, 344⟩ g I start area o l cost msg m)
    (linked : Linked p I start (base, code)) (avoid : Avoid l [(0, 8)] 344)
    (fits : Within [(0, 8)] area)
    (run : ∀ q, Seat writerAssert p H ⟨sp, depth, 344⟩ g I start area o ((0, 8, w) :: l) cost msg
      q → Text.Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable sp 8 ∧ CheckedArrives p ⟨pc, r, storeLE 8 m sp w⟩ post := by
  have done := keep (w := w) h linked 0 8 avoid fits (by decide)
    (fun _ => Scan.read_eight _ _ _) run
  rwa [show sp + word 0 = sp from BitVec.add_zero _] at done

local notation "At" => Stage p H sp g depth I start o
local notation "fields" => located link q o v kind i start

/-- The function passes the options, the writer table and the buffer. -/
private theorem pass (h : At (here + 1254) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      At there fields cost size msg u ∧ u.regs 1 = here + 1270 ∧ u.regs 10 = q ∧
        u.regs 11 = btcdRV64WriterITabBase ∧ u.regs 12 = o := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have object : readLE s.mem (sp + 88) 8 = q := h.know (88, 8, _) (by field_mem)
  have cell : readLE s.mem (sp + 184) 8 = o := h.know (184, 8, _) (by field_mem)
  rv_window text ex
  simp only [h.stack, object, cell]
  exact ⟨h.get (by decide), h.get (by decide), _, .refl,
    h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, rfl, rfl, rfl, rfl⟩

/-- The callee opens its frame. -/
private theorem openFrame {back : Word} (h : At there fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (deep : 64 ≤ depth)
    (link : s.regs 1 = back) (table : s.regs 11 = btcdRV64WriterITabBase) (arg : s.regs 12 = o) :
    CheckedArrives p s fun u =>
      Inner p H (sp - word 64) g (depth - 64) I start o (there + 40) (passed o back fields) cost
        size msg u ∧ u.regs 10 = s.regs 10 ∧ u.regs 11 = btcdRV64WriterITabBase ∧
        u.regs 12 = o := by
  refine from_pc h.pc ?_
  have frame := h.seat.locals.frame
  have linked := env.texts (there, btcdRV64WriteDigestExtensions) (by simp [texts])
  have text := linked.now frame
  have ex := linked.1
  dsimp only at text ex
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound
  rv_window text ex
  simp only [h.stack, h.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff]; omega)]
  have seat : Seat writerAssert p H ⟨sp - word 64, depth - 64, 344⟩ g I start (lowered 64 area) o
      (Fields.lowered 64 fields) cost msg s.mem := h.seat.deeper (k := 64) deep rfl
  have base : sp + -64 = sp - word 64 := (BitVec.sub_eq_add_neg _ _).symm
  rv_window text ex
  simp only [h.stack, link, base]
  refine keepBase seat linked (of_decide_eq_true rfl) (by decide) fun q0 seat text => ?_
  rv_window text ex
  simp only [h.stack, link, base]
  refine keepBase (seat.forget fun _ => .tail _) linked (of_decide_eq_true rfl) (by decide)
    fun q1 seat text => ?_
  rv_window text ex
  simp only [table]
  refine keep seat linked 80 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q2 seat text => ?_
  rv_window text ex
  simp only [arg]
  refine keep seat linked 88 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q3 seat text => ?_
  exact ⟨_, .refl, ⟨rfl, rfl, h.thread, seat, h.short⟩, rfl, table, arg⟩

/-- The callee tests the extension flag. -/
private theorem test {back : Word} {l : Fields} {depth' : Nat}
    (h : Inner p H sp g depth' I start o (there + 40) (passed o back l) cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (arg : s.regs 10 = q)
    (table : s.regs 11 = btcdRV64WriterITabBase) (last : s.regs 12 = o) :
    CheckedArrives p s fun u =>
      Inner p H sp g depth' I start o (if ext.isSome then there + 54 else there + 218)
        (passed o back l) cost size msg u ∧ u.regs 10 = q ∧ u.regs 11 = btcdRV64WriterITabBase ∧
        u.regs 12 = o := by
  refine from_pc h.pc ?_
  have linked := env.texts (there, btcdRV64WriteDigestExtensions) (by simp [texts])
  have text := linked.now h.seat.locals.frame
  have ex := linked.1
  dsimp only at text ex
  have options := env.inputs.options
  have bytes : Span (fun x => p.readable x ∧ I x) q 1 := by
    simpa using options.object.field 0 1 (by decide)
  have flag : readLE s.mem q 1 = if ext.isSome then 1 else 0 := by
    rw [h.seat.locals.frame.read (bytes.mono fun _ h => h.2)]
    have byte : readLE start q 1 = (start q).zeroExtend 64 := by simp [readLE]
    rw [byte, options.flag]
    split <;> rfl
  rv_window text ex
  simp only [arg, flag]
  refine ⟨⟨Nat.mod_one _, bytes.mono fun _ h => h.1⟩, ?_⟩
  cases ext with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, BEq.rfl]
    exact ⟨_, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl, arg, table, last⟩
  | some x =>
    simp only [Option.isSome_some, ↓reduceIte]
    rw [ite_eq_right (by decide)]
    rv_window text ex
    exact ⟨_, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl, arg, table, last⟩

/-- The function enters writeDigestExtensions, which tests the flag. -/
theorem Stage.flag (h : At (here + 1254) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (deep : 64 ≤ depth)
    (next : ∀ t, Inner p H (sp - word 64) g (depth - 64) I start o
        (if ext.isSome then there + 54 else there + 218) (passed o (here + 1270) fields) cost size
        msg t → t.regs 10 = q → t.regs 11 = btcdRV64WriterITabBase → t.regs 12 = o →
      Served p lib post t) : Served p lib post s := by
  refine .block (pass h env) fun t ⟨ht, t1, t10, t11, t12⟩ => ?_
  refine .block (openFrame ht env deep t1 t11 t12) fun u ⟨hu, u10, u11, u12⟩ => ?_
  exact .block (test hu env (u10.trans t10) u11 u12) fun w ⟨hw, w10, w11, w12⟩ =>
    next w hw w10 w11 w12

end BtcLean.Impl.ISA.RV64.Taproot

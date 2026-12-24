import BtcLean.Impl.ISA.RV64.TaprootInput

/-!
  # The annex hash in the btcd BIP341 message on RV64

  If the options hold an annex hash, the function appends its 32 bytes.

  Checked claims:
  * The message holds the hash of the annex exactly if there is an annex.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g o q link : Word}
  {depth e fee cost size i most : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8}
  {s : State} {post : State → Prop} {v : Args} {kind : UInt8} {outs : List TxOut}
  {annex : Option (List UInt8)} {ext : Option ScriptPathExtension}

local notation "At" => Stage p H sp g depth I start o
local notation "fields" => located link q o v kind i start

/-- The function tests the pointer to the annex hash. -/
private theorem testAnnex (h : At (here + 948) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      At (if annex.isSome then here + 954 else here + 974) fields cost size msg u := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have pointer : readLE s.mem (sp + 168) 8 = readLE start (q + 8) 8 :=
    h.know (168, 8, _) (by field_mem)
  rv_window text ex
  simp only [h.stack, pointer]
  refine ⟨h.get (by decide), _, .refl, h.goto ⟨?_, h.stack, h.thread⟩ rfl⟩
  dsimp only
  have options := env.inputs.options
  rcases annex with _ | a
  · rw [ite_eq_left (beq_iff_eq.mpr (options.plain rfl))]
    rfl
  rw [ite_eq_right fun same => (options.annexed a rfl).1 (beq_iff_eq.mp same)]
  rfl

/-- The function passes the slice from the options. -/
private theorem passAnnex (h : At (here + 954) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) {a : List UInt8}
    (some : annex = some a) :
    CheckedArrives p s fun u =>
      At btcdRV64BufferWriteTrampolineBase fields cost size msg u ∧ u.regs 1 = here + 974 ∧
        Sends o (readLE start (q + 8) 8) u := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have options := env.inputs.options
  have object : readLE s.mem (sp + 88) 8 = q := h.know (88, 8, _) (by field_mem)
  have cell : readLE s.mem (sp + 184) 8 = o := h.know (184, 8, _) (by field_mem)
  have ptr := field options.object options.aligned 8 8 (by decide) (.inr rfl) rfl
  have len := field options.object options.aligned 16 8 (by decide) (.inr rfl) rfl
  have cap := field options.object options.aligned 24 8 (by decide) (.inr rfl) rfl
  have slice := (options.annexed a some).2
  have total := slice.size
  have enough := slice.room
  rw [BitVec.add_assoc] at total enough
  have frame := h.seat.locals.frame
  rv_window text ex
  simp only [h.stack, object, cell]
  rw [show readLE s.mem (q + 8) 8 = _ from frame.read ptr.2,
    show readLE s.mem (q + 16) 8 = _ from frame.read len.2,
    show readLE s.mem (q + 24) 8 = _ from frame.read cap.2]
  exact ⟨h.get (by decide), ptr.1, len.1, cap.1, h.get (by decide), _, .refl,
    h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, rfl, rfl, rfl, total, enough⟩

/-- The message holds the hash of the annex if there is one. -/
theorem Stage.annexed (h : At (here + 948) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (small : size + 32 ≤ most) (room : cost + fee ≤ H.room start)
    (next : ∀ t, At (here + 974) fields (cost + fee) (size + 32) (msg ++ annexPart annex) t →
      Served p lib post t) : Served p lib post s := by
  refine .block (testAnnex h env) fun t ht => ?_
  rcases annex with _ | a
  · refine next t (?_ : At _ _ _ _ (msg ++ []) t)
    rw [List.append_nil]
    exact ht.relax (fun _ => id) (by omega) (by omega)
  have slice := (env.inputs.options.annexed a rfl).2
  refine .block (passAnnex ht env rfl) fun t ⟨ht, t1, args⟩ => ?_
  exact ht.hash env t1 (by decide) args slice.span slice.bytes (of_decide_eq_true rfl) small room
    next

end BtcLean.Impl.ISA.RV64.Taproot

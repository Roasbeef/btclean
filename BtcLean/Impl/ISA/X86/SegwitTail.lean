import BtcLean.Impl.ISA.X86.SegwitAmount

/-!
  # The end of the btcd BIP143 serializer on x86-64

  The last two fields are the lock time and the hash type. The serializer
  splits the hash type into bytes before it writes the lock time. Then it
  returns without an error.

  Checked claims:
  * The appended bytes are the encodings of the two fields.
  * The routine returns to its caller with the saved link.
-/

namespace BtcLean.Impl.ISA.X86.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (TxRead.body)
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g tab d o z : Word} {link : Word × Word}
  {depth e fee cost size i : Nat} {I : Word → Prop} {start first : Memory} {v : Args}
  {raw msg : List UInt8} {l : Fields} {s : State} {post : State → Prop}

/-- The state after a step, at an offset from the entry of the serializer. -/
local notation "Stage'" => Stage p H sp g tab d depth I start first o z

/-- The serializer appends the lock time. -/
theorem Stage.lockTime (h : Stage' (here + 1389) (base link tab d o z v) cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (small : size + 4 < 2 ^ 61)
    (next : ∀ t, Stage' (here + 1439) (base link tab d o z v) cost (size + 4)
      (msg ++ Codec.encode (TxRead.body start v.tx).lockTime) t → Served p lib post t) :
    Served p lib post s := by
  have frame := h.seat.frame
  have field := env.header 56 4 (by decide)
  have whole := env.header 56 8 (by decide)
  have at_ : readLE s.mem (v.tx + 56) 4 = readLE start (v.tx + 56) 4 := frame.read field.2
  have txAt : readLE s.mem (sp + 104) 8 = v.tx := h.seat.holds (104, 8, v.tx) (by field_mem)
  have cellAt : readLE s.mem (sp + 160) 8 = o := h.seat.holds (160, 8, o) (by field_mem)
  refine .block (storeLock h.seat env.code env.user h.run txAt cellAt field.1
    (env.user.write (part h.cell.1.write))) fun t ⟨tr, t3, tm⟩ => ?_
  have writes : Changes [(o, 8)] s.mem t.mem := by
    rw [tm]
    exact .store (off := 0) (List.mem_singleton_self _) (by decide) (BitVec.add_zero _).symm _ _
  have h4 := h.object (t := t) h.cell writes h.apart tr (of_decide_eq_true rfl)
  have value : ShaReply.argument t.mem o 4 = Codec.encode (TxRead.body start v.tx).lockTime := by
    rw [tm]
    refine stored4 _ _ ?_
    rw [at_]
    change BitVec.truncate 32 (readLE start (v.tx + 56) 4) =
      BitVec.truncate 32 (readLE start (v.tx + 56) 8)
    simp only [readLE]
    bv_decide
  have sends := sendLockTime h4.seat env.code env.user env.push h4.run
    (h4.seat.holds (192, 8, tab) (by field_mem)) (h4.seat.holds (200, 8, d) (by field_mem))
  rw [t3] at sends
  exact h4.emit env h4.cell (input := Codec.encode (TxRead.body start v.tx).lockTime)
    (show 4 ≤ 8 by decide) value sends (show 4 ≤ 8 by decide) (by decide) small
    (of_decide_eq_true rfl) next

/-- The serializer appends the hash type. -/
theorem Stage.hashType (h : Stage' (here + 1439) (base link tab d o z v) cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (small : size + 4 < 2 ^ 61)
    (next : ∀ t, Stage' (here + 1486) (base link tab d o z v) cost (size + 4)
    (msg ++ Codec.encode v.hashType) t →
      Served p lib post t) : Served p lib post s := by
  refine h.through env (input := Codec.encode v.hashType) (show 4 ≤ 8 by decide)
    (storeType h.seat env.code env.user h.run (h.seat.holds (52, 4, typeWord v) (by field_mem))
      (h.seat.holds (160, 8, o) (by field_mem)) (env.user.write (part h.cell.1.write)))
    (fun m => stored4 _ _ (by unfold typeWord; simp))
    (fun u hu => sendHashType hu.seat env.code env.user env.push hu.run
      (hu.seat.holds (192, 8, tab) (by field_mem)) (hu.seat.holds (200, 8, d) (by field_mem)))
      (by decide) small (of_decide_eq_true rfl) (of_decide_eq_true rfl) next

/-- The serializer returns. -/
theorem Stage.leave (h : Stage' (here + 1486) l cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (linkAt : (184, 8, link.1) ∈ l)
    (canonical : link.1.toNat < 2 ^ 47) :
    CheckedArrives p s (fun u => Runs link.1 (sp + 192) g u ∧ u.mem = s.mem) := by
  have saved : readLE s.mem (sp + 184) 8 = link.1 := h.seat.holds _ linkAt
  refine block h.seat env.code h.run fun f fs text ex => ?_
  x86_block text
  simp only [h.run.stack]
  exact ⟨h.seat.get env.user (by decide), h.seat.get env.user (by decide),
    by erw [saved]; exact canonical, ⟨saved, rfl, h.run.thread, h.run.low, h.run.high⟩⟩

end BtcLean.Impl.ISA.X86.Segwit

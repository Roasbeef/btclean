import BtcLean.Impl.ISA.X86.SegwitOutpoint
import BtcLean.Impl.ISA.SerializerAmount

/-!
  # The fields in the scratch object of the btcd BIP143 serializer on x86-64

  The amount, the sequence, the lock time and the hash type go through the
  same eight bytes of scratch. The serializer stores each of them and then
  writes the object.

  Checked claims:
  * The appended bytes are the encodings of the four fields.
-/

namespace BtcLean.Impl.ISA.X86.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (TxRead.input TxRead.body)
open BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g tab d o z a b c x : Word}
  {link : Word × Word}
  {depth e fee cost size i n cap : Nat} {I : Word → Prop} {start first m : Memory} {v : Args}
  {raw msg input : List UInt8} {l : Fields} {s t : State} {post : State → Prop}

/-- The state after a step, at an offset from the entry of the serializer. -/
local notation "Stage'" => Stage p H sp g tab d depth I start first o z

/-- The fields that are known in this part of the run. -/
local notation "fields" => (96, 8, row start v i) :: base link tab d o z v

/-- The fields with the output mode and its odd successor. -/
local notation "modes" => (56, 4, mode v ||| 1) :: (60, 4, mode v) :: fields

/-- The serializer stores one field in the scratch object and appends it. -/
theorem Stage.through (h : Stage' a l cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (fits : input.length ≤ 8)
    (store : CheckedArrives p s fun u => Runs b sp g u ∧ u.regs 3 = o ∧
    u.mem = storeLE input.length s.mem o x)
    (value : ∀ m, ShaReply.argument (storeLE input.length m o x) o (word input.length) = input)
    (send : ∀ t, Stage' b l cost size msg t → CheckedArrives p t fun u =>
      Enters btcdAMD64ShaWriteBase c sp g t.mem u ∧ Sends d (t.regs 3) input.length 8 u)
    (canonical : c.toNat < 2 ^ 47) (small : size + input.length < 2 ^ 61)
    (avoid : Avoids l [(0, 32)])
    (avoid0 : Avoids l [])
    (next : ∀ t, Stage' c l cost (size + input.length) (msg ++ input) t → Served p lib post t) :
    Served p lib post s := by
  refine .block store fun u ⟨ur, u3, um⟩ => ?_
  have writes : Changes [(o, 8)] s.mem u.mem := by
    rw [um]
    exact .store (off := 0) (List.mem_singleton_self _) (by omega) (BitVec.add_zero _).symm _ _
  have hu := h.object h.cell writes h.apart ur avoid0
  have sends := send u hu
  rw [u3] at sends
  exact hu.emit env hu.cell fits (by rw [um]; exact value _) sends fits canonical small avoid next

/-- Half of the scratch object. -/
theorem part {P : Word → Prop} (own : Span P o 8) : Span P o 4 :=
  ⟨by have := own.1; omega, fun j hj => own.2 j (by omega)⟩

/-- The serializer saves the output mode and appends the amount. -/
theorem Stage.amount (h : Stage' (here + 1008) fields cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (small : size + 8 < 2 ^ 61)
    (next : ∀ t, Stage' (here + 1073) modes cost (size + 8)
      (msg ++ Codec.encode (UInt64.ofBitVec v.amount)) t → Served p lib post t) :
    Served p lib post s := by
  refine .block (storeMode h.seat env.code env.user h.run
    (h.seat.holds (52, 4, typeWord v) (by field_mem)))
    fun t ⟨tr, tm⟩ => ?_
  have low (w : Word) (lt : w &&& 0xffffffff = w) (q : Memory) (a : Word) :
      readLE (storeLE 4 q a w) a 4 = w := (RV64.slot_four _ _ _).trans lt
  have h1 := h.put (t := { t with mem := storeLE 4 s.mem (sp + 60) (typeWord v &&& 31) })
    (b := here + 1026) 60 4 _ (mode v) rfl (of_decide_eq_true rfl) (by decide)
    (low _ (by bv_decide) _ _) ⟨tr.pc, tr.stack, tr.thread, tr.low, tr.high⟩
  have h2 := h1.put (t := t) (b := here + 1026) 56 4 _ (mode v ||| 1) tm (of_decide_eq_true rfl)
    (by decide) (by rw [tm]; exact low (mode v ||| 1) (by unfold mode; bv_decide) _ _) tr
  have eight : (Codec.encode (UInt64.ofBitVec v.amount)).length = 8 := rfl
  refine h2.through env (input := Codec.encode (UInt64.ofBitVec v.amount)) (x := v.amount)
    (by rw [eight]) (storeAmount h2.seat env.code env.user h2.run
      (h2.seat.holds (88, 8, v.amount) (by field_mem)) (h2.seat.holds (160, 8, o) (by field_mem))
      (env.user.write h2.cell.1.write))
    (fun m => SerializerWord.read64 (Scan.read_eight _ _ _))
    (fun u hu => sendAmount hu.seat env.code env.user env.push hu.run
      (hu.seat.holds (192, 8, tab) (by field_mem)) (hu.seat.holds (200, 8, d) (by field_mem)))
      (by decide) small (of_decide_eq_true rfl) (of_decide_eq_true rfl) next

/-- The serializer appends the sequence of the signed input. -/
theorem Stage.sequence (h : Stage' (here + 1073) modes cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (small : size + 4 < 2 ^ 61)
    (next : ∀ t, Stage' (here + 1123) modes cost (size + 4)
      (msg ++ Codec.encode (TxRead.input start (row start v i)).sequence) t → Served p lib post t) :
    Served p lib post s := by
  have field := env.field 88 4 (by decide)
  have at_ : readLE s.mem (row start v i + 88) 4 = readLE start (row start v i + 88) 4 :=
    h.seat.frame.read field.2
  refine h.through env (input := Codec.encode (TxRead.input start (row start v i)).sequence)
    (show 4 ≤ 8 by decide) (storeSequence h.seat env.code env.user h.run
      (h.seat.holds (96, 8, row start v i) (by field_mem))
      (h.seat.holds (160, 8, o) (by field_mem))
      field.1 (env.user.write (part h.cell.1.write)))
    (fun m => stored4 _ _ (by rw [at_]; rfl))
    (fun u hu => sendSequence hu.seat env.code env.user env.push hu.run
      (hu.seat.holds (192, 8, tab) (by field_mem)) (hu.seat.holds (200, 8, d) (by field_mem)))
      (by decide) small (of_decide_eq_true rfl) (of_decide_eq_true rfl) next

end BtcLean.Impl.ISA.X86.Segwit

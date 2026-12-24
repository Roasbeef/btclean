import BtcLean.Impl.ISA.RV64.SegwitSelected

/-!
  # The output hash of the btcd BIP143 serializer on RV64

  The hash type decides which hash stands for the outputs. The serializer
  takes the cached hash, hashes the output at the index of the input, or
  writes the zero hash.

  Checked claims:
  * The appended bytes are `hashOutputs` for every hash type, also when SINGLE
    has no output at the index.
-/

namespace BtcLean.Impl.ISA.RV64.Segwit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Core.Copy (Prefix)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize BtcLean.Script.Sighash

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g tab d o z a q link : Word}
  {depth e fee cost size i : Nat} {I : Word → Prop} {start first m : Memory} {v : Args}
  {raw msg : List UInt8} {l : Fields} {s u : State} {post : State → Prop}

/-- The state after a step, at an offset from the entry of the serializer. -/
local notation "Stage'" => Stage p H sp g tab d depth I start first o z

/-- The fields that are known in this part of the run. -/
local notation "fields" => (120, 8, row start v i) :: base link tab d o z v

/-- The fields with the output mode and its odd successor. -/
local notation "modes" => (72, 4, mode v ||| 1) :: (76, 4, mode v) :: fields

private theorem odd (v : Args) : mode v ||| 1 = 3 ↔ isSingle v.hashType ∨ isNone v.hashType := by
  simp only [mode, typeWord, isSingle, isNone, baseType, beq_iff_eq, ← UInt32.toBitVec_inj]
  rw [UInt32.toBitVec_and, show (0x1f : UInt32).toBitVec = 0x1f#32 from rfl,
    show (3 : UInt32).toBitVec = 3#32 from rfl, show (2 : UInt32).toBitVec = 2#32 from rfl]
  generalize v.hashType.toBitVec = x
  constructor
  · intro h
    by_contra no
    rw [not_or] at no
    obtain ⟨h1, h2⟩ := no
    bv_decide
  rintro (h | h) <;> bv_decide

private theorem three (v : Args) : mode v = 3 ↔ isSingle v.hashType := by
  simp only [mode, typeWord, isSingle, baseType, beq_iff_eq, ← UInt32.toBitVec_inj]
  rw [UInt32.toBitVec_and, show (0x1f : UInt32).toBitVec = 0x1f#32 from rfl,
    show (3 : UInt32).toBitVec = 3#32 from rfl]
  generalize v.hashType.toBitVec = x
  constructor <;> intro h <;> bv_decide

/-- The signed comparison decides whether the output exists. -/
private theorem signed {n k : Nat} (hn : n ≤ 2 ^ 61) (hk : k ≤ 2 ^ 61) {c : Word}
    (size : c.toNat = k) : (word n).toInt < c.toInt ↔ n < k := by
  have wn : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega)]
  omega

/-- The serializer appends `hashOutputs`. -/
theorem Stage.outputs (h : Stage' (here + 932) modes cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (hashed : Hashed start v)
    (small : size + 32 < 2 ^ 61)
    (room : cost + (H.charge 32 + (H.charge 120 + fee + fee + fee)) ≤ H.room first)
    (next : ∀ t, Stage' (here + 1158) (base link tab d o z v)
      (cost + (H.charge 32 + (H.charge 120 + fee + fee + fee))) (size + 32)
      (msg ++ hashOutputs (TxRead.body start v.tx).outputs.val i v.hashType) t →
      Served p lib post t) :
    Served p lib post s := by
  have count := env.header 40 8 (by decide) (.inr rfl) rfl
  have countAt : readLE s.mem (v.tx + 40) 8 = readLE start (v.tx + 40) 8 :=
    h.seat.frame.read count.2
  have modeAt : readLE s.mem (sp + 72) 4 = mode v ||| 1 := h.seat.holds (72, 4, _) (by field_mem)
  have flagAt : readLE s.mem (sp + 76) 4 = mode v := h.seat.holds (76, 4, mode v) (by field_mem)
  have txAt : readLE s.mem (sp + 128) 8 = v.tx := h.seat.holds (128, 8, v.tx) (by field_mem)
  have indexAt : readLE s.mem (sp + 96) 8 = v.index := h.seat.holds (96, 8, v.index) (by field_mem)
  have route := routeOutputs (r := s.regs) h.seat env.code h.stack h.thread modeAt flagAt txAt
    indexAt count.1
  rw [countAt] at route
  refine .block (route |> from_pc h.pc) fun u ⟨u2, u27, um, upc⟩ => ?_
  have hu := h.goto ⟨upc, u2, u27⟩ um
  have tabAt := hu.seat.holds (208, 8, tab) (by field_mem)
  have sinkAt := hu.seat.holds (216, 8, d) (by field_mem)
  have some_ : ∀ q ∈ base link tab d o z v, q ∈ modes := fun q mem => by
    simp only [List.mem_cons]; exact .inr (.inr (.inr mem))
  by_cases plain : mode v ||| 1 = 3
  swap
  · rw [ite_eq_left plain] at hu
    have no := (odd v).not.mp plain
    rw [not_or] at no
    refine hu.cached env 64 rfl (by decide)
      (sendOutputs (r := u.regs) hu.seat env.code hu.stack hu.thread tabAt sinkAt
        (hu.seat.holds (144, 8, v.hashes) (by field_mem))
        ⟨Nat.mod_one _, by simpa using env.hashes.1.field 0 1 (by decide)⟩ |> from_pc hu.pc)
      (by decide) small (of_decide_eq_true rfl) fun w hw => next w ?_
    rw [hashOutputs, ite_eq_right no.1, ite_eq_right no.2, ← hashed.2.2]
    exact (hw.forget some_).weaken (by omega) le_rfl
  rw [ite_eq_right (not_not.mpr plain)] at hu
  have few : TxRead.count start (v.tx + 32) ≤ 2 ^ 61 := by
    have := env.tx.outs.1
    omega
  have fewIn : TxRead.count start (v.tx + 8) ≤ 2 ^ 61 := by
    have := env.tx.ins.1
    omega
  have sized : (readLE start (v.tx + 40) 8).toNat = TxRead.count start (v.tx + 32) := by
    rw [TxRead.count, BitVec.add_assoc]
    rfl
  have test : (mode v = 3 ∧ v.index.toInt < (readLE start (v.tx + 40) 8).toInt) ↔
      isSingle v.hashType ∧ i < TxRead.count start (v.tx + 32) := by
    rw [env.index.1, three, signed (by have := env.index.2; omega) few sized]
  by_cases one : isSingle v.hashType ∧ i < TxRead.count start (v.tx + 32)
  · rw [ite_eq_left (test.mpr one)] at hu
    refine hu.single env small one.2 room fun w hw => next w ?_
    have there : (TxRead.body start v.tx).outputs.val[i]? =
        some (TxRead.output start (TxRead.entry start (v.tx + 32) i)) := by
      rw [List.getElem?_eq_getElem (by rw [TxRead.body_outputs]; exact one.2)]
      exact congrArg some (List.getElem_ofFn _)
    rw [hashOutputs, ite_eq_left one.1, there]
    exact hw
  rw [ite_eq_right (test.not.mpr one)] at hu
  refine hu.zeroed env (sendNoOutputs (r := u.regs) hu.seat env.code hu.stack hu.thread tabAt sinkAt
    (hu.seat.holds (176, 8, z) (by field_mem)) |> from_pc hu.pc) (by decide) small
    (of_decide_eq_true rfl) fun w hw => ?_
  refine .block (joinNoOutputs (r := w.regs) hw.seat env.code hw.stack hw.thread |> from_pc hw.pc)
    fun x ⟨xpc, x2, x27, xm⟩ => next x ?_
  have hx := (hw.goto ⟨xpc, x2, x27⟩ xm |>.forget some_).weaken (more :=
    cost + (H.charge 32 + (H.charge 120 + fee + fee + fee))) (by omega) le_rfl
  have zeros : hashOutputs (TxRead.body start v.tx).outputs.val i v.hashType = zeroHash := by
    rw [hashOutputs]
    by_cases sing : isSingle v.hashType
    · rw [ite_eq_left sing, List.getElem?_eq_none (by
        rw [TxRead.body_outputs]
        exact Nat.le_of_not_lt fun lt => one ⟨sing, lt⟩)]
    rw [ite_eq_right sing, ite_eq_left (((odd v).mp plain).resolve_left sing)]
  rw [zeros]
  exact hx

end BtcLean.Impl.ISA.RV64.Segwit

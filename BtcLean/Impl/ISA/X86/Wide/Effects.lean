import BtcLean.Impl.ISA.X86.Wide.Call
import BtcLean.Impl.ISA.X86.Wide.EffectSet

/-!
  # The effect of each instruction on an explicit state

  The definition of `execute` has one case for each instruction. These rules
  state the cases one by one for a state with named parts. The symbolic
  execution rewrites with them.

  Checked claims:
  * Each rule holds by evaluation of the definition.
-/

namespace BtcLean.Impl.ISA.X86.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)

variable {n k k' len : Nat} {pc v : Word} {r : Nat → Word} {f g : Flags} {m : Memory} {fs : Word}
  {i j : Nat} {d a b : Operand} {seg signed left high aligned : Bool} {base index : Option Nat}

/-- The state in which the operands are read. -/
local notation "next" => State.mk (pc + BitVec.ofNat 64 len) r f m fs

/-- The state before the instruction. -/
local notation "here" => State.mk pc r f m fs

/-- ADD. -/
@[wide_effect] theorem execute_add :
    execute (.alu .add n d a) len here = some (finish next n d (read next n d + read next n a)
      (plus (read next n d) (read next n a) false)) := rfl

/-- OR. -/
@[wide_effect] theorem execute_or :
    execute (.alu .or n d a) len here = some (finish next n d (read next n d ||| read next n a)
      (bits (read next n d ||| read next n a))) := rfl

/-- ADC. -/
@[wide_effect] theorem execute_adc :
    execute (.alu .adc n d a) len here = f.below.map (fun c => finish next n d
      (read next n d + read next n a + bit n c) (plus (read next n d) (read next n a) c)) := rfl

/-- SBB. -/
@[wide_effect] theorem execute_sbb :
    execute (.alu .sbb n d a) len here = f.below.map (fun c => finish next n d
      (read next n d - read next n a - bit n c) (borrow (read next n d) (read next n a) c)) := rfl

/-- AND. -/
@[wide_effect] theorem execute_and :
    execute (.alu .and n d a) len here = some (finish next n d (read next n d &&& read next n a)
      (bits (read next n d &&& read next n a))) := rfl

/-- SUB. -/
@[wide_effect] theorem execute_sub :
    execute (.alu .sub n d a) len here = some (finish next n d (read next n d - read next n a)
      (minus (read next n d) (read next n a))) := rfl

/-- XOR. -/
@[wide_effect] theorem execute_xor :
    execute (.alu .xor n d a) len here = some (finish next n d (read next n d ^^^ read next n a)
      (bits (read next n d ^^^ read next n a))) := rfl

/-- CMP. -/
@[wide_effect] theorem execute_cmp :
    execute (.alu .cmp n d a) len here =
      some ⟨pc + BitVec.ofNat 64 len, r, minus (read next n d) (read next n a), m, fs⟩ := rfl

/-- TEST. -/
@[wide_effect] theorem execute_test :
    execute (.test n a b) len here =
      some ⟨pc + BitVec.ofNat 64 len, r, bits (read next n a &&& read next n b), m, fs⟩ := rfl

/-- NOT. -/
@[wide_effect] theorem execute_not :
    execute (.not n d) len here = some (write next n d (~~~read next n d)) := rfl

/-- NEG. -/
@[wide_effect] theorem execute_neg :
    execute (.neg n d) len here =
      some (finish next n d (-read next n d) (minus 0 (read next n d))) := rfl

/-- INC. -/
@[wide_effect] theorem execute_inc :
    execute (.inc n d) len here =
      some (finish next n d (read next n d + 1) (counted f (read next n d + 1))) := rfl

/-- DEC. -/
@[wide_effect] theorem execute_dec :
    execute (.dec n d) len here =
      some (finish next n d (read next n d - 1) (counted f (read next n d - 1))) := rfl

/-- An instruction without an effect. -/
@[wide_effect] theorem execute_nop :
    execute .nop len here = some next := rfl

/-- MOV. -/
@[wide_effect] theorem execute_mov :
    execute (.mov n d a) len here = some (write next n d (read next n a)) := rfl

/-- A signed extension. -/
@[wide_effect] theorem execute_signed :
    execute (.extend true k n i a) len here =
      some (write next n (.reg i) ((read next k a).signExtend n)) := rfl

/-- An unsigned extension. -/
@[wide_effect] theorem execute_unsigned :
    execute (.extend false k n i a) len here =
      some (write next n (.reg i) ((read next k a).setWidth n)) := rfl

/-- LEA. -/
@[wide_effect] theorem execute_lea :
    execute (.lea n i a) len here =
      some (write next n (.reg i) ((location next a).setWidth n)) := rfl

/-- The sign of RAX for a division. -/
@[wide_effect] theorem execute_signs :
    execute (.signs n) len here = some (write next n (.reg 2)
      (if (read next n (.reg 0)).toInt < 0 then -1 else 0)) := rfl

/-- BSWAP. -/
@[wide_effect] theorem execute_bswap :
    execute (.bswap n i) len here =
      some (write next n (.reg i) (swap n (read next n (.reg i)))) := rfl

/-- SETcc. -/
@[wide_effect] theorem execute_setcc :
    execute (.setcc k d) len here = (f.test k).map (fun c => write next 8 d (bit 8 c)) := rfl

/-- CMOVcc. -/
@[wide_effect] theorem execute_cmov :
    execute (.cmov k n i a) len here = (f.test k).map (fun c =>
      write next n (.reg i) (if c then read next n a else read next n (.reg i))) := rfl

/-- Jcc. -/
@[wide_effect] theorem execute_jcc :
    execute (.jcc k v) len here = (f.test k).map (fun c =>
      ⟨if c then pc + BitVec.ofNat 64 len + v else pc + BitVec.ofNat 64 len, r, f, m, fs⟩) := rfl

/-- A signed product in two registers. -/
@[wide_effect] theorem execute_signedMul :
    execute (.mul true n a) len here = some (writePair next n
      (read next n (.reg 0) * read next n a) (signedHighPart (read next n (.reg 0)) (read next n a))
      (.bit (decide ((read next n (.reg 0) * read next n a).toInt ≠
        (read next n (.reg 0)).toInt * (read next n a).toInt)))) := rfl

/-- An unsigned product in two registers. -/
@[wide_effect] theorem execute_unsignedMul :
    execute (.mul false n a) len here = some (writePair next n
      (read next n (.reg 0) * read next n a) (highPart (read next n (.reg 0)) (read next n a))
      (.bit (decide (2 ^ n ≤ (read next n (.reg 0)).toNat * (read next n a).toNat)))) := rfl

/-- A product in one register. -/
@[wide_effect] theorem execute_imul :
    execute (.imul n i a b) len here = some (finish next n (.reg i) (read next n a * read next n b)
      (.bit (decide ((read next n a * read next n b).toInt ≠
        (read next n a).toInt * (read next n b).toInt)))) := rfl

/-- A division. -/
@[wide_effect] theorem execute_div :
    execute (.div signed n a) len here =
      (quotients signed (read next n (.reg 2)) (read next n (.reg 0)) (read next n a)).map fun v =>
        writePair next n v.1 v.2 .unknown := rfl

/-- A shift or rotation. -/
@[wide_effect] theorem execute_turn {op : Turn} {count : Option Nat} :
    execute (.turn op n d count) len here =
      turn next n d (read next n d) (places next n count) op := rfl

/-- A double shift. -/
@[wide_effect] theorem execute_double {count : Option Nat} :
    execute (.double left n d i count) len here =
      some (double next left n d (read next n d) (read next n (.reg i)) (places next n count)) :=
  rfl

/-- A literal shift count. -/
@[wide_effect] theorem execute_count :
    places here n (some k) = k := rfl

/-- A shift count in CL for 64 bits. -/
@[wide_effect] theorem execute_count64 :
    places here 64 none = (r 1).toNat % 64 := rfl

/-- A shift count in CL for 32 bits. -/
@[wide_effect] theorem execute_count32 :
    places here 32 none = (r 1).toNat % 32 := rfl

/-- BT. -/
@[wide_effect] theorem execute_bt :
    execute (.bt n a b) len here = some ⟨pc + BitVec.ofNat 64 len, r,
      .tested ((read next n a).getLsbD ((read next n b).toNat % n)) f.zero, m, fs⟩ := rfl

/-- XCHG. -/
@[wide_effect] theorem execute_xchg :
    execute (.xchg n d i) len here = some (write (write next n d (read next n (.reg i))) n (.reg i)
      (read next n d)) := rfl

/-- XADD. -/
@[wide_effect] theorem execute_xadd :
    execute (.xadd n d i) len here = some (if inMemory d then
        finish (write next n d (read next n d + read next n (.reg i))) n (.reg i) (read next n d)
          (plus (read next n d) (read next n (.reg i)) false)
      else finish (write next n (.reg i) (read next n d)) n d
        (read next n d + read next n (.reg i))
        (plus (read next n d) (read next n (.reg i)) false)) := rfl

/-- PUSH. -/
@[wide_effect] theorem execute_push :
    execute (.push a) len here = some ⟨pc + BitVec.ofNat 64 len, put r 4 (r 4 - 8), f,
      storeLE 8 m (r 4 - 8) (read next 64 a), fs⟩ := rfl

/-- POP. -/
@[wide_effect] theorem execute_pop :
    execute (.pop i) len here = some ⟨pc + BitVec.ofNat 64 len,
      put (put r 4 (r 4 + 8)) i (readLE m (r 4) 8), f, m, fs⟩ := rfl

/-- LEAVE. -/
@[wide_effect] theorem execute_leave :
    execute .leave len here = some ⟨pc + BitVec.ofNat 64 len,
      put (put r 4 (r 5 + 8)) 5 (readLE m (r 5) 8), f, m, fs⟩ := rfl

/-- A direct jump. -/
@[wide_effect] theorem execute_jmp :
    execute (.jmp v) len here = some ⟨pc + BitVec.ofNat 64 len + v, r, f, m, fs⟩ := rfl

/-- An indirect jump. -/
@[wide_effect] theorem execute_jump :
    execute (.jump a) len here = some ⟨read next 64 a, r, f, m, fs⟩ := rfl

/-- A direct call. -/
@[wide_effect] theorem execute_call :
    execute (.call v) len here = some ⟨pc + BitVec.ofNat 64 len + v, put r 4 (r 4 - 8), f,
      storeLE 8 m (r 4 - 8) (pc + BitVec.ofNat 64 len), fs⟩ := rfl

/-- An indirect call. -/
@[wide_effect] theorem execute_invoke :
    execute (.invoke a) len here = some ⟨read next 64 a, put r 4 (r 4 - 8), f,
      storeLE 8 m (r 4 - 8) (pc + BitVec.ofNat 64 len), fs⟩ := rfl

/-- A return. -/
@[wide_effect] theorem execute_ret :
    execute .ret len here = some ⟨readLE m (r 4) 8, put r 4 (r 4 + 8), f, m, fs⟩ := rfl

/-- Load a vector register. -/
@[wide_effect] theorem execute_vectorLoad :
    execute (.move aligned (.reg i) a) len here =
      some ⟨pc + BitVec.ofNat 64 len, putHalves r i (halves next a), f, m, fs⟩ := rfl

/-- Store a vector register. -/
@[wide_effect] theorem execute_vectorStore :
    execute (.move aligned (.mem seg base index k v) a) len here =
      some ⟨pc + BitVec.ofNat 64 len, r, f,
        storeLE 8 (storeLE 8 m (addressOf next seg base index k v) (halves next a).1)
          (addressOf next seg base index k v + 8) (halves next a).2, fs⟩ := rfl

/-- Store a vector register at a distance from the next instruction. -/
@[wide_effect] theorem execute_vectorStoreRip :
    execute (.move aligned (.rip v) a) len here =
      some ⟨pc + BitVec.ofNat 64 len, r, f,
        storeLE 8 (storeLE 8 m (pc + BitVec.ofNat 64 len + v) (halves next a).1)
          (pc + BitVec.ofNat 64 len + v + 8) (halves next a).2, fs⟩ := rfl

/-- Load the low half and clear the high one. -/
@[wide_effect] theorem execute_load :
    execute (.load n i a) len here = some ⟨pc + BitVec.ofNat 64 len,
      putHalves r i ((read next n a).setWidth 64, 0), f, m, fs⟩ := rfl

/-- Store the low half. -/
@[wide_effect] theorem execute_store :
    execute (.store n d i) len here = some (write next n d ((r (low i)).setWidth n)) := rfl

/-- Copy the low half. -/
@[wide_effect] theorem execute_merge :
    execute (.merge i j) len here =
      some ⟨pc + BitVec.ofNat 64 len, put r (low i) (r (low j)), f, m, fs⟩ := rfl

/-- An operation on lanes. -/
@[wide_effect] theorem execute_lanes {op : Lanes} :
    execute (.lanes op i a) len here = some ⟨pc + BitVec.ofNat 64 len,
      putHalves r i (op.apply (halves next (.reg i)) (halves next a)), f, m, fs⟩ := rfl

/-- PSHUFD. -/
@[wide_effect] theorem execute_shuffle :
    execute (.shuffle i a k) len here = some ⟨pc + BitVec.ofNat 64 len, putHalves r i
      (twin (laneAt (halves next a) (k % 4)) (laneAt (halves next a) (k / 4 % 4)),
        twin (laneAt (halves next a) (k / 16 % 4)) (laneAt (halves next a) (k / 64 % 4))),
      f, m, fs⟩ := rfl

/-- A shift of lanes. -/
@[wide_effect] theorem execute_shiftLanes :
    execute (.shiftLanes left n i k) len here = some ⟨pc + BitVec.ofNat 64 len, putHalves r i
      (shiftLane left n k (r (low i)), shiftLane left n k (r (low i + 1))), f, m, fs⟩ := rfl

/-- A shift of bytes. -/
@[wide_effect] theorem execute_shiftBytes :
    execute (.shiftBytes left i k) len here = some ⟨pc + BitVec.ofNat 64 len,
      putHalves r i (shiftBytes left k (halves next (.reg i))), f, m, fs⟩ := rfl

/-- BTS. -/
@[wide_effect] theorem execute_bts :
    execute (.bts n a b) len here = some (finish next n a
      (read next n a ||| 1#n <<< ((read next n b).toNat % n))
      (.tested ((read next n a).getLsbD ((read next n b).toNat % n)) f.zero)) := rfl

/-- BTR. -/
@[wide_effect] theorem execute_btr :
    execute (.btr n a b) len here = some (finish next n a
      (read next n a &&& ~~~(1#n <<< ((read next n b).toNat % n)))
      (.tested ((read next n a).getLsbD ((read next n b).toNat % n)) f.zero)) := rfl

/-- BTC. -/
@[wide_effect] theorem execute_btc :
    execute (.btc n a b) len here = some (finish next n a
      (read next n a ^^^ 1#n <<< ((read next n b).toNat % n))
      (.tested ((read next n a).getLsbD ((read next n b).toNat % n)) f.zero)) := rfl

/-- BSF. -/
@[wide_effect] theorem execute_bsf :
    execute (.bsf n i a) len here = scan next n i (read next n a) (lowest (read next n a)) := rfl

/-- BSR. -/
@[wide_effect] theorem execute_bsr :
    execute (.bsr n i a) len here = scan next n i (read next n a) (highest (read next n a)) := rfl

/-- TZCNT. -/
@[wide_effect] theorem execute_tzcnt :
    execute (.tzcnt n i a) len here = if read next n a = 0 then none
      else some (finish next n (.reg i) (BitVec.ofNat n (lowest (read next n a))) .unknown) := rfl

/-- CMPXCHG. -/
@[wide_effect] theorem execute_cmpxchg :
    execute (.cmpxchg n d i) len here = some (if read next n (.reg 0) = read next n d
      then finish next n d (read next n (.reg i)) (minus (read next n (.reg 0)) (read next n d))
      else finish next n (.reg 0) (read next n d)
        (minus (read next n (.reg 0)) (read next n d))) := by
  change some (ite _ _ _) = some (ite _ _ _)
  rfl

/-- REP STOSQ. -/
@[wide_effect] theorem execute_repStosq :
    execute .repStosq len here = filled next 8 (repeatWord m (r 7) (r 1).toNat (r 0)) := rfl

/-- REP STOSD. -/
@[wide_effect] theorem execute_repStosd :
    execute .repStosd len here = filled next 4 (repeatDword m (r 7) (r 1).toNat (r 0)) := rfl

/-- REP MOVSQ. -/
@[wide_effect] theorem execute_repMovsq : execute .repMovsq len here = copied next := rfl

/-- SHUFPD. -/
@[wide_effect] theorem execute_shufpd :
    execute (.shufpd i a k) len here = some ⟨pc + BitVec.ofNat 64 len, putHalves r i
      (if k % 2 = 0 then r (low i) else r (low i + 1),
        if k / 2 % 2 = 0 then (halves next a).1 else (halves next a).2), f, m, fs⟩ := rfl

/-- Store one half of a vector register. -/
@[wide_effect] theorem execute_storeHalf :
    execute (.storeHalf high d i) len here =
      some (write next 64 d (r (if high then low i + 1 else low i))) := rfl

/-- The halves of a register. -/
@[wide_effect] theorem halves_reg :
    halves here (.reg i) = (r (low i), r (low i + 1)) := rfl

/-- The halves of an operand in memory. -/
@[wide_effect] theorem halves_mem :
    halves here (.mem seg base index k v) = (readLE m (addressOf here seg base index k v) 8,
      readLE m (addressOf here seg base index k v + 8) 8) := rfl

/-- The halves of an operand at a distance from the next instruction. -/
@[wide_effect] theorem halves_rip :
    halves here (.rip v) = (readLE m (pc + v) 8, readLE m (pc + v + 8) 8) := rfl

/-- Read an immediate operand. -/
@[wide_effect] theorem read_imm :
    read here n (.imm v) = v.setWidth n := rfl

/-- Read an operand in memory. -/
@[wide_effect] theorem read_mem :
    read here n (.mem seg base index k v) =
      (readLE m (addressOf here seg base index k v) (n / 8)).setWidth n := rfl

/-- Read an operand at a distance from the next instruction. -/
@[wide_effect] theorem read_rip :
    read here n (.rip v) = (readLE m (pc + v) (n / 8)).setWidth n := rfl

/-- Write a register. -/
@[wide_effect] theorem write_reg {x : BitVec n} :
    write here n (.reg i) x = ⟨pc, putReg r n i x, f, m, fs⟩ := rfl

/-- Write an operand in memory. -/
@[wide_effect] theorem write_mem {x : BitVec n} :
    write here n (.mem seg base index k v) x =
      ⟨pc, r, f, storeLE (n / 8) m (addressOf here seg base index k v) (x.setWidth 64), fs⟩ := rfl

/-- Write an operand at a distance from the next instruction. -/
@[wide_effect] theorem write_rip {x : BitVec n} :
    write here n (.rip v) x = ⟨pc, r, f, storeLE (n / 8) m (pc + v) (x.setWidth 64), fs⟩ := rfl

/-- Write a result with its flags. -/
@[wide_effect] theorem write_finish {x : BitVec n} :
    finish here n d x g = write ⟨pc, r, g, m, fs⟩ n d x := rfl

/-- Write RAX and RDX. -/
@[wide_effect] theorem writePair_rule {x y : BitVec n} : writePair here n x y g =
    ⟨pc, putReg (putReg r n 0 x) n 2 y, g, m, fs⟩ := rfl

/-- A base. -/
@[wide_effect] theorem address_base :
    addressOf here false (some i) none k v = r i + v := by simp [addressOf]

/-- A base and an index. -/
@[wide_effect] theorem address_both :
    addressOf here false (some i) (some j) k v = r i + r j <<< k + v := by simp [addressOf]

/-- An index. -/
@[wide_effect] theorem address_index :
    addressOf here false none (some j) k v = r j <<< k + v := by simp [addressOf]

/-- A fixed address. -/
@[wide_effect] theorem address_none :
    addressOf here false none none k v = v := by simp [addressOf]

/-- A distance from the thread base. -/
@[wide_effect] theorem address_thread :
    addressOf here true none none k v = fs + v := by simp [addressOf]

/-- A base in the thread segment. -/
@[wide_effect] theorem address_threadBase :
    addressOf here true (some i) none k v = fs + r i + v := by simp [addressOf]

/-- The address of an operand. -/
@[wide_effect] theorem address_operand :
    location here (.mem seg base index k v) = addressOf here seg base index k v := rfl

/-- The address at a distance from the next instruction. -/
@[wide_effect] theorem address_rip :
    location here (.rip v) = pc + v := rfl

end BtcLean.Impl.ISA.X86.Wide

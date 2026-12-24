import BtcLean.Impl.ISA.RV64.SegwitOutpoint
import BtcLean.Impl.ISA.RV64.SegwitScript
import BtcLean.Impl.ISA.WitnessScriptCode

/-!
  # The script code in the btcd BIP143 serializer on RV64

  The serializer writes the script code with its length. For a P2WPKH program
  it writes the matching P2PKH script from six new objects of one byte and
  from the hash in the program.

  Checked claims:
  * The appended bytes are the serialized script code in both cases.
-/

namespace BtcLean.Impl.ISA.RV64.Segwit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g tab d o z a b b' c link : Word}
  {depth e fee cost size i : Nat} {I : Word → Prop} {start first m : Memory} {v : Args}
  {raw msg : List UInt8} {l : Fields} {s : State} {post : State → Prop}

/-- The state after a step, at an offset from the entry of the serializer. -/
local notation "Stage'" => Stage p H sp g tab d depth I start first o z

/-- The serializer appends one constant byte from a new object. -/
private theorem Stage.byte (h : Stage' a l cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (x : Word) (value : UInt8)
    (same : x.truncate 8 = value.toBitVec)
    (asks : CheckedArrives p s (Asks .one b sp g s.mem)) (even : b &&& ~~~1 = b)
    (store : ∀ t, Stage' b l (cost + H.charge 1) size msg t → Span p.writable (t.regs 10) 1 →
      CheckedArrives p t fun u => u.pc = b' ∧ u.regs 2 = sp ∧ u.regs 27 = g ∧
        u.regs 10 = t.regs 10 ∧ u.mem = storeLE 1 t.mem (t.regs 10) x)
    (send : ∀ t, Stage' b' l (cost + H.charge 1) size msg t →
      CheckedArrives p t fun u => Enters btcdRV64ShaWriteBase c sp g t.mem u ∧
        Sends d (t.regs 10) 1 1 u) (even' : c &&& ~~~1 = c)
    (room : cost + H.charge 1 ≤ H.room first) (small : size + 1 < 2 ^ 61)
    (avoid : Avoid l [(8, 32)]) (avoid' : Avoid l [(8, 8)]) (avoid0 : Avoid l [])
    (next : ∀ t, Stage' c l (cost + H.charge 1) (size + 1) (msg ++ [value]) t →
      Served p lib post t) : Served p lib post s := by
  refine h.ask env .one asks even room avoid' fun t q t10 own clear _ ht => ?_
  refine .block (store t ht (by rw [t10]; exact own.1.write)) fun u ⟨upc, u2, u27, u10, um⟩ => ?_
  rw [t10] at u10 um
  have writes : Changes [(q, 1)] t.mem u.mem := by
    rw [um]
    exact .store (off := 0) (List.mem_singleton_self _) (by decide) (BitVec.add_zero _).symm _ _
  have hu := ht.object own writes clear ⟨upc, u2, u27⟩ avoid0
  have done := (own.1.own (List.mem_singleton_self _) writes : GoEffect p writerAssert H sp _ 0 _ _)
  have sends := send u hu
  rw [u10] at sends
  refine hu.emit env (own.after done.grown) (input := [value]) le_rfl ?_ sends le_rfl even' small
    avoid next
  change [UInt8.ofBitVec (u.mem (q + word 0))] = _
  rw [um, show q + word 0 = q from BitVec.add_zero _]
  simp only [storeLE, BitVec.sub_self]
  change [UInt8.ofBitVec ((x >>> 0).truncate 8)] = _
  rw [BitVec.ushiftRight_zero, same]

/-- A byte of the script code in memory. -/
private theorem rawByte (env : Env p lib H depth I start e fee v raw i) {j : Nat}
    (hj : j < raw.length) : raw[j]? = some (UInt8.ofBitVec (start (v.script + word j))) := by
  have small := env.size.2.2
  have fits : (word raw.length).toNat = raw.length := Nat.mod_eq_of_lt (by omega)
  conv_lhs => rw [← env.bytes]
  simp only [ShaReply.argument, List.getElem?_ofFn, fits, hj, ↓reduceDIte]
  rfl

/-- The test of the program form agrees with the bytes of the script code. -/
private theorem form (env : Env p lib H depth I start e fee v raw i) :
    KeyHash start v.script v.size ↔ WitnessScriptCode.KeyHash raw := by
  have small := env.size.2.2
  have load (q : Word) (k : UInt8) :
      readLE start q 1 = k.toBitVec.zeroExtend 64 ↔ UInt8.ofBitVec (start q) = k := by
    have one : readLE start q 1 = (start q).zeroExtend 64 := by simp [readLE]
    rw [one]
    constructor
    · intro h
      have low := congrArg (BitVec.truncate 8) h
      simp only [BitVec.truncate, BitVec.zeroExtend] at low
      have eq : start q = k.toBitVec := by bv_decide
      rw [eq]
    rintro rfl
    rfl
  have len : v.size = 22 ↔ raw.length = 22 := by
    rw [env.size.1]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    intro h
    rw [h]
    rfl
  rw [KeyHash, WitnessScriptCode.KeyHash, len]
  refine and_congr_right fun size => ?_
  rw [rawByte env (by omega), rawByte env (by omega), Option.some_inj, Option.some_inj, ← load,
    ← load, show v.script + word 0 = v.script from BitVec.add_zero _]
  exact Iff.rfl

/-- A script code of any other form goes to WriteVarBytes. -/
private theorem Stage.varBytes (h : Stage' (here + 770) l cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (x13 : s.regs 13 = v.script)
    (x14 : s.regs 14 = v.size) (tabAt : readLE s.mem (sp + 208) 8 = tab)
    (sinkAt : readLE s.mem (sp + 216) 8 = d) (capAt : readLE s.mem (sp + 88) 8 = v.cap)
    (small : size + raw.length + 9 < 2 ^ 60) (room : cost + fee ≤ H.room first)
    (avoid : Avoid l [(8, 48)])
    (next : ∀ t, Stage' (here + 782) l (cost + fee) (size + raw.length + 9)
      (msg ++ serializeScriptCode raw) t → Served p lib post t) : Served p lib post s := by
  refine .block (sendScript (r := s.regs) h.seat env.code h.stack h.thread tabAt sinkAt capAt
    |> from_pc h.pc) fun u ⟨⟨upc, u1, u2, u27, um⟩, u10, u11, u12, u13, u14, u15⟩ => ?_
  have frame := h.seat.frame
  have fits : (word raw.length).toNat = raw.length := Nat.mod_eq_of_lt (by omega)
  have short := h.short
  obtain ⟨source, apart⟩ := h.input env.script.1 env.script.2
  rw [x13] at u13
  rw [x14, env.size.1] at u14
  refine (env.wire.script I start msg raw u ⟨upc, by rw [um]; exact env.varBytes.now frame,
    by rw [u1]; decide, by rw [u2, u27, um]; exact frame.enter env.deep (by decide : 56 ≤ 224)⟩
    (by rw [u10, um]; exact h.seat.table)
    (by rw [u2, u11, um]; exact h.seat.sink.enter frame env.deep (by decide : 56 ≤ 224))
    (by omega) u12 u14 (by rw [u15]; exact env.size.2.1)
    (by rw [u2, u13, um]; exact source.enter frame env.deep (by decide : 56 ≤ 224))
    (.single (by rw [u11, u13]; exact apart))
    (by
      rw [u13, u14, um]
      exact (frame.argument (by rw [fits]; exact env.script.2)).trans env.bytes)
    (by
      have := h.seat.effect.grown.room
      rw [um]
      omega)).run fun t ⟨⟨tpc, t2, t27⟩, stream, effect⟩ => next t ?_
  rw [u2, u11, um] at effect
  rw [u11] at stream
  refine h.move effect ?_ (h.seat.sent effect stream (by decide) avoid)
    ⟨tpc.trans u1, t2.trans u2, t27.trans u27⟩ ?_
  · intro r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact h.zero.2.1.flip
    exact h.slot (off := 8) (by decide : 8 + 48 ≤ 224)
  rw [List.length_append, serializeScriptCode, List.length_append]
  have := CompactSize.encode_length_le (UInt64.ofNat raw.length)
  omega

/-- The fields that are known in this part of the run. -/
local notation "fields" => (120, 8, row start v i) :: base link tab d o z v

private theorem Stage.reads (h : Stage' a l cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (len : raw.length = 22) (j : Nat)
    (lt : j < 22) :
    readLE s.mem (v.script + word j) 1 = readLE start (v.script + word j) 1 :=
  h.seat.frame.read (env.script.2.field j 1 (by omega))

/-- The serializer appends the script code of a P2WPKH program. -/
private theorem Stage.program (h : Stage' (here + 478) fields cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (x5 : s.regs 5 = 0)
    (keyhash : KeyHash start v.script v.size) (small : size + 26 < 2 ^ 60)
    (room : cost + 6 * H.charge 1 ≤ H.room first)
    (next : ∀ t, Stage' (here + 782) fields (cost + 6 * H.charge 1) (size + 26)
      (msg ++ serializeScriptCode (WitnessScriptCode.expand raw)) t → Served p lib post t) :
    Served p lib post s := by
  have bytes := (form env).mp keyhash
  have len := bytes.1
  refine .block (saveExcess (r := s.regs) h.seat env.code h.stack h.thread |> from_pc h.pc)
    fun t1 ⟨tpc, sp1, g1, tm⟩ => ?_
  rw [x5] at tm
  have h1 := h.put 112 8 0 0 tm (of_decide_eq_true rfl) (by decide)
    (by rw [tm]; exact Scan.read_eight _ _ _) ⟨tpc, sp1, g1⟩
  refine h1.byte env 0x19 0x19 rfl
    (askPrefix (r := t1.regs) h1.seat env.code h1.stack h1.thread |> from_pc h1.pc) (by decide)
    (fun u hu own => putPrefix (r := u.regs) hu.seat env.code hu.stack hu.thread own
      |> from_pc hu.pc)
    (fun u hu => sendPrefix (r := u.regs) hu.seat env.code hu.stack hu.thread
      (hu.seat.holds (208, 8, tab) (by field_mem)) (hu.seat.holds (216, 8, d) (by field_mem))
      |> from_pc hu.pc) (by decide) (by omega) (by omega) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) fun t2 h2 => ?_
  refine h2.byte env 0x76 0x76 rfl
    (askDup (r := t2.regs) h2.seat env.code h2.stack h2.thread |> from_pc h2.pc) (by decide)
    (fun u hu own => putDup (r := u.regs) hu.seat env.code hu.stack hu.thread own |> from_pc hu.pc)
    (fun u hu => sendDup (r := u.regs) hu.seat env.code hu.stack hu.thread
      (hu.seat.holds (208, 8, tab) (by field_mem)) (hu.seat.holds (216, 8, d) (by field_mem))
      |> from_pc hu.pc) (by decide) (by omega) (by omega) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) fun t3 h3 => ?_
  refine h3.byte env (-87) 0xa9 rfl
    (askHash160 (r := t3.regs) h3.seat env.code h3.stack h3.thread |> from_pc h3.pc) (by decide)
    (fun u hu own => putHash160 (r := u.regs) hu.seat env.code hu.stack hu.thread own
      |> from_pc hu.pc)
    (fun u hu => sendHash160 (r := u.regs) hu.seat env.code hu.stack hu.thread
      (hu.seat.holds (208, 8, tab) (by field_mem)) (hu.seat.holds (216, 8, d) (by field_mem))
      |> from_pc hu.pc) (by decide) (by omega) (by omega) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) fun t4 h4 => ?_
  refine h4.byte env 0x14 0x14 rfl
    (askPush (r := t4.regs) h4.seat env.code h4.stack h4.thread |> from_pc h4.pc) (by decide)
    (fun u hu own => putPush (r := u.regs) hu.seat env.code hu.stack hu.thread own |> from_pc hu.pc)
    (fun u hu => sendPush (r := u.regs) hu.seat env.code hu.stack hu.thread
      (hu.seat.holds (208, 8, tab) (by field_mem)) (hu.seat.holds (216, 8, d) (by field_mem))
      |> from_pc hu.pc) (by decide) (by omega) (by omega) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) fun t5 h5 => ?_
  have r0 := h5.reads env len 0 (by decide)
  have r1 := h5.reads env len 1 (by decide)
  rw [show v.script + word 0 = v.script from BitVec.add_zero _] at r0
  have one (j : Nat) (lt : j < 22) : DataAccess p.readable (v.script + word j) 1 :=
    ⟨Nat.mod_one _, env.script.1.field j 1 (by omega)⟩
  have first := one 0 (by decide)
  rw [show v.script + word 0 = v.script from BitVec.add_zero _] at first
  have hash : (raw.drop 2).length = 20 := by rw [List.length_drop, len]
  have tail : ShaReply.argument start (v.script + 2) (word 20) = raw.drop 2 := by
    refine List.ext_getElem? fun j => ?_
    rw [List.getElem?_drop]
    by_cases lt : j < 20
    · rw [rawByte env (by omega)]
      have fits : j < (word 20).toNat := lt
      simp only [ShaReply.argument, List.getElem?_ofFn, fits, ↓reduceDIte]
      rw [show word (2 + j) = 2 + BitVec.ofNat 64 j from BitVec.ofNat_add _ _, ← BitVec.add_assoc]
    rw [List.getElem?_eq_none (l := raw) (by omega), List.getElem?_eq_none]
    rw [ShaReply.argument, List.length_ofFn]
    exact Nat.le_of_not_lt lt
  refine h5.slice env (input := raw.drop 2) (cap := v.cap.toNat - 2) (by
      rw [hash]
      exact sendHash (r := t5.regs) h5.seat env.code h5.stack h5.thread
        (h5.seat.holds (208, 8, tab) (by field_mem)) (h5.seat.holds (216, 8, d) (by field_mem))
        (h5.seat.holds (112, 8, 0) (by field_mem)) (h5.seat.holds (136, 8, v.script) (by field_mem))
        (h5.seat.holds (88, 8, v.cap) (by field_mem)) first (one 1 (by decide))
        (r0.trans keyhash.2.1) (r1.trans keyhash.2.2) (by have := env.size.2.1; omega)
        |> from_pc h5.pc)
    (by have := env.size.2.1; omega) (by rw [hash]; exact env.script.1.field 2 20 (by omega))
    (by rw [hash]; exact env.script.2.field 2 20 (by omega)) (by rw [hash]; exact tail) (by decide)
    (by omega) (of_decide_eq_true rfl) fun t6 h6 => ?_
  refine h6.byte env (-120) 0x88 rfl
    (askEqualVerify (r := t6.regs) h6.seat env.code h6.stack h6.thread |> from_pc h6.pc) (by decide)
    (fun u hu own => putEqualVerify (r := u.regs) hu.seat env.code hu.stack hu.thread own
      |> from_pc hu.pc)
    (fun u hu => sendEqualVerify (r := u.regs) hu.seat env.code hu.stack hu.thread
      (hu.seat.holds (208, 8, tab) (by field_mem)) (hu.seat.holds (216, 8, d) (by field_mem))
      |> from_pc hu.pc) (by decide) (by omega) (by omega) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) fun t7 h7 => ?_
  refine h7.byte env (-84) 0xac rfl
    (askCheckSig (r := t7.regs) h7.seat env.code h7.stack h7.thread |> from_pc h7.pc) (by decide)
    (fun u hu own => putCheckSig (r := u.regs) hu.seat env.code hu.stack hu.thread own
      |> from_pc hu.pc)
    (fun u hu => sendCheckSig (r := u.regs) hu.seat env.code hu.stack hu.thread
      (hu.seat.holds (208, 8, tab) (by field_mem)) (hu.seat.holds (216, 8, d) (by field_mem))
      |> from_pc hu.pc) (by decide) (by omega) (by omega) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) fun t8 h8 => ?_
  refine .block (joinScript (r := t8.regs) h8.seat env.code h8.stack h8.thread |> from_pc h8.pc)
    fun t9 ⟨pc9, sp9, g9, m9⟩ => next t9 ?_
  have h9 := ((h8.goto ⟨pc9, sp9, g9⟩ m9).forget (l' := fields) fun q mem => .tail _ mem).weaken
    (more := cost + 6 * H.charge 1) (n := size + 26) (by omega) (by omega)
  rw [WitnessScriptCode.serialize_program bytes]
  simpa only [List.append_assoc] using h9

/-- The serializer appends the script code. -/
theorem Stage.scriptCode (h : Stage' (here + 432) fields cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (small : size + raw.length + 26 < 2 ^ 60)
    (room : cost + (6 * H.charge 1 + fee) ≤ H.room first)
    (next : ∀ t, Stage' (here + 782) fields (cost + (6 * H.charge 1 + fee)) (size + raw.length + 26)
      (msg ++ serializeScriptCode (WitnessScriptCode.expand raw)) t → Served p lib post t) :
    Served p lib post s := by
  have sized : v.size = 22 → raw.length = 22 := fun eq => by
    have lt := env.size.2.2
    have num := congrArg BitVec.toNat (env.size.1.symm.trans eq)
    rwa [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at num
  have same : KeyHash s.mem v.script v.size ↔ KeyHash start v.script v.size := by
    refine and_congr_right fun eq => ?_
    have r0 := h.reads env (sized eq) 0 (by decide)
    have r1 := h.reads env (sized eq) 1 (by decide)
    rw [show v.script + word 0 = v.script from BitVec.add_zero _] at r0
    rw [r0, show readLE s.mem (v.script + 1) 1 = readLE start (v.script + 1) 1 from r1]
  have one (j : Nat) (lt : j < raw.length) : DataAccess p.readable (v.script + word j) 1 :=
    ⟨Nat.mod_one _, env.script.1.field j 1 (by omega)⟩
  let _ : Decidable (KeyHash s.mem v.script v.size) := Classical.propDecidable _
  refine .block (routeScript (r := s.regs) h.seat env.code h.stack h.thread
    (h.seat.holds (80, 8, v.size) (by field_mem)) (h.seat.holds (136, 8, v.script) (by field_mem))
    (fun eq => by simpa [word] using one 0 (by have := sized eq; omega))
    (fun eq => one 1 (by have := sized eq; omega)) (fun eq zero => ?_) |> from_pc h.pc)
    fun t ⟨t2, t27, tm, route⟩ => ?_
  · have top := env.script.1.1
    have num := congrArg BitVec.toNat zero
    have len := sized eq
    have bound := v.script.isLt
    rw [BitVec.toNat_add] at num
    change (v.script.toNat + 2) % 2 ^ 64 = 0 at num
    omega
  by_cases key : KeyHash s.mem v.script v.size
  · rw [ite_eq_left key] at route
    refine (h.goto ⟨route.1, t2, t27⟩ tm).program env route.2 (same.mp key) (by omega) (by omega)
      fun u hu => next u (hu.weaken (by omega) (by omega))
  rw [ite_eq_right key] at route
  refine (h.goto ⟨route.1, t2, t27⟩ tm).varBytes env route.2.1 route.2.2
    (by rw [tm]; exact h.seat.holds (208, 8, tab) (by field_mem))
    (by rw [tm]; exact h.seat.holds (216, 8, d) (by field_mem))
    (by rw [tm]; exact h.seat.holds (88, 8, v.cap) (by field_mem)) (by omega) (by omega)
    (of_decide_eq_true rfl) fun u hu => next u ?_
  rw [WitnessScriptCode.expand, ite_eq_right fun yes => key (same.mpr ((form env).mpr yes))]
  exact hu.weaken (by omega) (by omega)

end BtcLean.Impl.ISA.RV64.Segwit

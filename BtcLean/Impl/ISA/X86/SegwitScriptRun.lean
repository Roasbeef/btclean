import BtcLean.Impl.ISA.WitnessScriptCode
import BtcLean.Impl.ISA.X86.SegwitOutpoint
import BtcLean.Impl.ISA.X86.SegwitScript

/-!
  # The script code in the btcd BIP143 serializer on x86-64

  The serializer writes the script code with its length. For a P2WPKH program
  it writes the matching P2PKH script from six new objects of one byte and
  from the hash in the program.

  Checked claims:
  * The appended bytes are the serialized script code in both cases.
-/

namespace BtcLean.Impl.ISA.X86.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g tab d o z a b b' c : Word}
  {link : Word × Word}
  {depth e fee cost size i : Nat} {I : Word → Prop} {start first m : Memory} {v : Args}
  {raw msg : List UInt8} {l : Fields} {s : State} {post : State → Prop}

/-- The state after a step, at an offset from the entry of the serializer. -/
local notation "Stage'" => Stage p H sp g tab d depth I start first o z

/-- The serializer appends one constant byte from a new object. -/
private theorem Stage.byte (h : Stage' a l cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (x : Word) (value : UInt8)
    (same : x.truncate 8 = value.toBitVec)
    (asks : CheckedArrives p s (Asks .one b sp g s.mem)) (low : b.toNat < 2 ^ 47)
    (store : ∀ t, Stage' b l (cost + H.charge 1) size msg t → UserSpan p.writable (t.regs 0) 1 →
      CheckedArrives p t fun u => Runs b' sp g u ∧ u.regs 0 = t.regs 0 ∧
         u.mem = storeLE 1 t.mem (t.regs 0) x)
    (send : ∀ t, Stage' b' l (cost + H.charge 1) size msg t →
      CheckedArrives p t fun u => Enters btcdAMD64ShaWriteBase c sp g t.mem u ∧
        Sends d (t.regs 0) 1 1 u) (canonical' : c.toNat < 2 ^ 47)
    (room : cost + H.charge 1 ≤ H.room first) (small : size + 1 < 2 ^ 61)
    (avoid : Avoids l [(0, 32)]) (avoid' : Avoids l [(0, 8)]) (avoid0 : Avoids l [])
    (next : ∀ t, Stage' c l (cost + H.charge 1) (size + 1) (msg ++ [value]) t →
      Served p lib post t) : Served p lib post s := by
  refine h.ask env .one asks low room avoid' fun t q t0 own clear _ ht => ?_
  refine .block (store t ht (by rw [t0]; exact env.user.write own.1.write)) fun u ⟨ur, u0, um⟩ => ?_
  rw [t0] at u0 um
  have writes : Changes [(q, 1)] t.mem u.mem := by
    rw [um]
    exact .store (off := 0) (List.mem_singleton_self _) (by decide) (BitVec.add_zero _).symm _ _
  have hu := ht.object own writes clear ur avoid0
  have done := (own.1.own (List.mem_singleton_self _) writes : GoEffect p writerAssert H sp _ 0 _ _)
  have sends := send u hu
  rw [u0] at sends
  refine hu.emit env (own.after done.grown) (input := [value]) le_rfl ?_ sends le_rfl canonical'
    small
    avoid next
  change [UInt8.ofBitVec (u.mem (q + word 0))] = _
  rw [um, show q + word 0 = q from BitVec.add_zero _]
  simp only [storeLE, BitVec.sub_self]
  change [UInt8.ofBitVec ((x >>> 0).truncate 8)] = _
  rw [BitVec.ushiftRight_zero, same]

/-- A script code of any other form goes to WriteVarBytes. -/
private theorem Stage.varBytes (h : Stage' (here + 980) l cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (rdi : s.regs 7 = v.script)
    (rsi : s.regs 6 = v.size) (tabAt : readLE s.mem (sp + 192) 8 = tab)
    (sinkAt : readLE s.mem (sp + 200) 8 = d) (capAt : readLE s.mem (sp + 72) 8 = v.cap)
    (small : size + raw.length + 9 < 2 ^ 60) (room : cost + fee ≤ H.room first)
    (avoid : Avoids l [(0, 48)])
    (next : ∀ t, Stage' (here + 1008) l (cost + fee) (size + raw.length + 9)
      (msg ++ serializeScriptCode raw) t → Served p lib post t) : Served p lib post s := by
  refine .block (sendScript h.seat env.code env.user env.push h.run tabAt sinkAt capAt)
    fun u ⟨at_, u0, u3, u1, u7, u6, u8⟩ => ?_
  have frame := h.seat.frame
  have fits : (word raw.length).toNat = raw.length := Nat.mod_eq_of_lt (by omega)
  have short := h.short
  obtain ⟨source, apart⟩ := h.input env.script.1 env.script.2
  rw [rdi] at u7
  rw [rsi, env.size.1] at u6
  refine (env.wire.script I start msg raw u (fun _ => id) (fun _ _ => rfl)
    (at_.enter frame env.varBytes env.deep (by decide : 56 ≤ 8 + 208) (by decide))
    (by rw [u0]; exact (at_.hidden frame env.push).tables _ h.seat.table)
    (by rw [u3]; exact at_.sink frame env.deep (by decide : 56 ≤ 8 + 208) h.seat.sink)
    (by omega) u1 u6 (by rw [u8]; exact ⟨env.size.2.1, env.size.2.2.1⟩)
    (by rw [u7]; exact at_.source frame env.deep (by decide : 56 ≤ 8 + 208) source)
    (.single (by rw [u3, u7]; exact apart))
    (by
      rw [u7, u6, at_.argument frame env.push (by rw [fits]; exact source.2.1)]
      exact (frame.argument (by rw [fits]; exact env.script.2)).trans env.bytes)
    (by
      have := h.seat.effect.grown.room
      have := at_.room frame env.push
      omega)).bind fun t ⟨back, _, stream, effect⟩ => next t ?_
  have effect := at_.effect (qs := [(d, 120), (sp, 48)]) frame env.push effect fun r one => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact .inr ⟨_, .head _, by rw [u3]; exact .refl _⟩
    exact .inr ⟨_, .tail _ (.head _), by rw [at_.up]; exact .refl _⟩
  rw [u3] at stream
  refine h.move effect ?_ (h.seat.sent effect stream (by decide) avoid) (at_.back back) ?_
  · intro r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact h.zero.2.1.flip
    exact h.low (by decide : 48 ≤ 208)
  rw [List.length_append, serializeScriptCode, List.length_append]
  have := CompactSize.encode_length_le (UInt64.ofNat raw.length)
  omega

/-- The fields that are known in this part of the run. -/
local notation "fields" => (96, 8, row start v i) :: base link tab d o z v

private theorem Stage.reads (h : Stage' a l cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (len : raw.length = 22) (j : Nat)
    (lt : j < 22) :
    readLE s.mem (v.script + word j) 1 = readLE start (v.script + word j) 1 :=
  h.seat.frame.read (env.script.2.field j 1 (by omega))

/-- The serializer appends the script code of a P2WPKH program. -/
private theorem Stage.program (h : Stage' (here + 585) fields cost size msg s)
    (env : Env p lib H depth I start e fee v raw i)
    (keyhash : KeyHash start v.script v.size) (small : size + 26 < 2 ^ 60)
    (room : cost + 6 * H.charge 1 ≤ H.room first)
    (next : ∀ t, Stage' (here + 1008) fields (cost + 6 * H.charge 1) (size + 26)
      (msg ++ serializeScriptCode (WitnessScriptCode.expand raw)) t → Served p lib post t) :
    Served p lib post s := by
  have bytes := (form env.bytes env.size.1 env.size.2.2.2).mp keyhash
  have len := bytes.1
  refine h.byte env 0x19 0x19 rfl
    (askPrefix h.seat env.code env.user env.push h.run) (by decide)
    (fun u hu own => putPrefix hu.seat env.code hu.run own)
    (fun u hu => sendPrefix hu.seat env.code env.user env.push hu.run
      (hu.seat.holds (192, 8, tab) (by field_mem)) (hu.seat.holds (200, 8, d) (by field_mem)))
      (by decide) (by omega) (by omega) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) fun t2 h2 => ?_
  refine h2.byte env 0x76 0x76 rfl
    (askDup h2.seat env.code env.user env.push h2.run) (by decide)
    (fun u hu own => putDup hu.seat env.code hu.run own)
    (fun u hu => sendDup hu.seat env.code env.user env.push hu.run
      (hu.seat.holds (192, 8, tab) (by field_mem)) (hu.seat.holds (200, 8, d) (by field_mem)))
      (by decide) (by omega) (by omega) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) fun t3 h3 => ?_
  refine h3.byte env 0xa9 0xa9 rfl
    (askHash160 h3.seat env.code env.user env.push h3.run) (by decide)
    (fun u hu own => putHash160 hu.seat env.code hu.run own)
    (fun u hu => sendHash160 hu.seat env.code env.user env.push hu.run
      (hu.seat.holds (192, 8, tab) (by field_mem)) (hu.seat.holds (200, 8, d) (by field_mem)))
      (by decide) (by omega) (by omega) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) fun t4 h4 => ?_
  refine h4.byte env 0x14 0x14 rfl
    (askPush h4.seat env.code env.user env.push h4.run) (by decide)
    (fun u hu own => putPush hu.seat env.code hu.run own)
    (fun u hu => sendPush hu.seat env.code env.user env.push hu.run
      (hu.seat.holds (192, 8, tab) (by field_mem)) (hu.seat.holds (200, 8, d) (by field_mem)))
      (by decide) (by omega) (by omega) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) fun t5 h5 => ?_
  have r0 := h5.reads env len 0 (by decide)
  have r1 := h5.reads env len 1 (by decide)
  rw [show v.script + word 0 = v.script from BitVec.add_zero _] at r0
  have one (j : Nat) (lt : j < 22) : UserSpan p.readable (v.script + word j) 1 :=
    env.user.read (env.script.1.field j 1 (by omega))
  have first := one 0 (by decide)
  rw [show v.script + word 0 = v.script from BitVec.add_zero _] at first
  have hash : (raw.drop 2).length = 20 := by rw [List.length_drop, len]
  have tail : ShaReply.argument start (v.script + 2) (word 20) = raw.drop 2 := by
    refine List.ext_getElem? fun j => ?_
    rw [List.getElem?_drop]
    by_cases lt : j < 20
    · rw [rawByte env.bytes env.size.2.2.2 (by omega)]
      have fits : j < (word 20).toNat := lt
      simp only [ShaReply.argument, List.getElem?_ofFn, fits, ↓reduceDIte]
      rw [show word (2 + j) = 2 + BitVec.ofNat 64 j from BitVec.ofNat_add _ _, ← BitVec.add_assoc]
    rw [List.getElem?_eq_none (l := raw) (by omega), List.getElem?_eq_none]
    rw [ShaReply.argument, List.length_ofFn]
    exact Nat.le_of_not_lt lt
  refine h5.slice env (input := raw.drop 2) (cap := v.cap.toNat - 2) (by
      rw [hash]
      exact sendHash h5.seat env.code env.user env.push h5.run
        (h5.seat.holds (192, 8, tab) (by field_mem)) (h5.seat.holds (200, 8, d) (by field_mem))
        ((h5.seat.holds (64, 8, v.size) (by field_mem)).trans keyhash.1)
        (h5.seat.holds (112, 8, v.script) (by field_mem))
        (h5.seat.holds (72, 8, v.cap) (by field_mem)) first (one 1 (by decide))
        (r0.trans keyhash.2.1) (r1.trans keyhash.2.2) (by have := env.size.2.1; omega))
    (by have := env.size.2.1; omega) (by rw [hash]; exact env.script.1.field 2 20 (by omega))
    (by rw [hash]; exact env.script.2.field 2 20 (by omega)) (by rw [hash]; exact tail) (by decide)
    (by omega) (of_decide_eq_true rfl) (legal := by have := env.size.2.2.1; omega) fun t6 h6 => ?_
  refine h6.byte env 0x88 0x88 rfl
    (askEqualVerify h6.seat env.code env.user env.push h6.run) (by decide)
    (fun u hu own => putEqualVerify hu.seat env.code hu.run own)
    (fun u hu => sendEqualVerify hu.seat env.code env.user env.push hu.run
      (hu.seat.holds (192, 8, tab) (by field_mem)) (hu.seat.holds (200, 8, d) (by field_mem)))
      (by decide) (by omega) (by omega) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) fun t7 h7 => ?_
  refine h7.byte env 0xac 0xac rfl
    (askCheckSig h7.seat env.code env.user env.push h7.run) (by decide)
    (fun u hu own => putCheckSig hu.seat env.code hu.run own)
    (fun u hu => sendCheckSig hu.seat env.code env.user env.push hu.run
      (hu.seat.holds (192, 8, tab) (by field_mem)) (hu.seat.holds (200, 8, d) (by field_mem)))
      (by decide) (by omega) (by omega) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) fun t8 h8 => ?_
  refine .block (joinScript h8.seat env.code h8.run)
    fun t9 ⟨r9, m9⟩ => next t9 ?_
  have h9 := (h8.goto r9 m9).weaken
    (more := cost + 6 * H.charge 1) (n := size + 26) (by omega) (by omega)
  rw [WitnessScriptCode.serialize_program bytes]
  simpa only [List.append_assoc] using h9

/-- The serializer appends the script code. -/
theorem Stage.scriptCode (h : Stage' (here + 529) fields cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (small : size + raw.length + 26 < 2 ^ 60)
    (room : cost + (6 * H.charge 1 + fee) ≤ H.room first)
    (next : ∀ t, Stage' (here + 1008) fields (cost + (6 * H.charge 1 + fee))
    (size + raw.length + 26)
      (msg ++ serializeScriptCode (WitnessScriptCode.expand raw)) t → Served p lib post t) :
    Served p lib post s := by
  have sized : v.size = 22 → raw.length = 22 := fun eq => by
    have lt := env.size.2.2.2
    have num := congrArg BitVec.toNat (env.size.1.symm.trans eq)
    rwa [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at num
  have same : KeyHash s.mem v.script v.size ↔ KeyHash start v.script v.size := by
    refine and_congr_right fun eq => ?_
    have r0 := h.reads env (sized eq) 0 (by decide)
    have r1 := h.reads env (sized eq) 1 (by decide)
    rw [show v.script + word 0 = v.script from BitVec.add_zero _] at r0
    rw [r0, show readLE s.mem (v.script + 1) 1 = readLE start (v.script + 1) 1 from r1]
  have one (j : Nat) (lt : j < raw.length) : UserSpan p.readable (v.script + word j) 1 :=
    env.user.read (env.script.1.field j 1 (by omega))
  let _ : Decidable (KeyHash s.mem v.script v.size) := Classical.propDecidable _
  refine .block (routeScript h.seat env.code env.user h.run
    (h.seat.holds (64, 8, v.size) (by field_mem)) (h.seat.holds (112, 8, v.script) (by field_mem))
    (fun eq => by simpa [word] using one 0 (by have := sized eq; omega))
    (fun eq => one 1 (by have := sized eq; omega)) (fun eq zero => ?_))
    fun t ⟨tr, tm, route⟩ => ?_
  · have top := env.script.1.1
    have num := congrArg BitVec.toNat zero
    have len := sized eq
    have bound := v.script.isLt
    rw [BitVec.toNat_add] at num
    change (v.script.toNat + 2) % 2 ^ 64 = 0 at num
    omega
  by_cases key : KeyHash s.mem v.script v.size
  · rw [ite_eq_left key] at tr
    refine (h.goto tr tm).program env (same.mp key) (by omega) (by omega)
      fun u hu => next u (hu.weaken (by omega) (by omega))
  rw [ite_eq_right key] at tr
  refine (h.goto tr tm).varBytes env (route key).1 (route key).2
    (by rw [tm]; exact h.seat.holds (192, 8, tab) (by field_mem))
    (by rw [tm]; exact h.seat.holds (200, 8, d) (by field_mem))
    (by rw [tm]; exact h.seat.holds (72, 8, v.cap) (by field_mem)) (by omega) (by omega)
    (of_decide_eq_true rfl) fun u hu => next u ?_
  rw [WitnessScriptCode.expand, ite_eq_right fun yes =>
    key (same.mpr ((form env.bytes env.size.1 env.size.2.2.2).mpr yes))]
  exact hu.weaken (by omega) (by omega)

end BtcLean.Impl.ISA.X86.Segwit

import BtcLean.Impl.ISA.X86.MultisigDigest
import BtcLean.Impl.ISA.X86.SigCacheChecks
import BtcLean.Impl.ISA.X86.SigCacheKeys

/-!
  # The verdict on a pair in btcd's opcodeCheckMultiSig on x86-64

  The walk checks the signature against the key and the signature hash and goes
  back to its head.

  Checked claims:
  * The walk counts the signature as matched exactly when the Script rule for
    one ECDSA check accepts the pair, for any contract of CheckSignature with
    the signature caches that it allows, and so with no cache.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Call Item Turn answerFrom Signs)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop}
  {C : Word → Prop} {sp rec : Word}
  {depth i j index cost fee hashFee checkFee wireFee : Nat} {c : Call} {cur : Cursor}
  {flags : Script.Flags} {ctx : SpendContext} {script msg : List UInt8} {start first m : Memory}
  {t : Taken} {key sig : Item} {s u : State} {method : UInt8} {kind : BitVec 32}

/-- The library checks the signature with the record in the frame, for a
contract of CheckSignature with the signature caches that `C` allows. The cache
of the engine is one of them, and with a cache the key does not have 32
bytes. -/
theorem checkedBy {d : Nat}
    (h : Walked p H I sp depth c flags start first t cost (holdWords c t i j key sig kind) s.mem)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C)
    (check : SigCache.Checks p lib H d checkFee I start C) (fits : 8 + d ≤ depth)
    (dispatch : Linked p I start (btcdAMD64CheckSignatureBase, btcdAMD64CheckSignature))
    (allowed : C (readLE start (c.vm + 88) 8))
    (parsed : readLE start (c.vm + 88) 8 ≠ 0 → key.bytes.length ≠ 32)
    (turn : Turn c t.recs i j rec key sig) (run : Runs (here + 3217) sp c.thread s)
    (size : s.regs 3 = 32 ∧ s.regs 1 = 32) (hash : Digested p H sp depth (s.regs 0) msg s.mem)
    (len : msg.length = 32) (room : cost + checkFee ≤ H.room first) :
    Served p lib (fun v => (Runs (here + 3423) sp c.thread v ∧
        (v.regs 0).truncate 8 = Ecdsa.verdict key.bytes sig.bytes.dropLast msg) ∧
      Walked p H I sp depth c flags start first t (cost + checkFee) (passWords c t i j) v.mem)
      s := by
  have user := needs.user
  have code := needs.code
  have f := h.paused.frame
  refine .block (clearRecord h.paused.begin code user run) fun u ⟨⟨run, same, u2⟩, k1⟩ => ?_
  refine Served.block (fillRecord (sc := readLE start (c.vm + 88) 8) k1 code user needs.deep run
    ((same 3 (by simp)).trans size.1) ((same 1 (by simp)).trans size.2) u2 fun m l k =>
      env.load user k.frame (off := 88) (k := 8) (by decide))
    fun v ⟨m, k, enters, v0, v3⟩ => ?_
  rw [same 0 (by simp)] at k
  have k0 := k.entered enters needs.deep
  have used := h.paused.grown.room
  have left := k0.effect.grown.room
  have short := (env.sig_at turn).2.2.1
  have at_off (off : Nat) : sp + word 400 + word off = sp + word (400 + off) := by
    rw [BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]
  have field (off : Nat) (x : Word)
      (mem : (400 + off, 8, x) ∈ recordWords key sig (s.regs 0) ++ (passWords c t i j ++
        buffers (saved s.mem sp))) : readLE v.mem (sp + word 400 + word off) 8 = x :=
    (congrArg (readLE v.mem · _) (at_off _)).trans (k0.holds (_, _, _) mem)
  refine (check v (sp + word 400) key.bytes sig.bytes.dropLast msg
    (enters.enter k.frame dispatch fits (by decide) (by decide)) (v0 ▸ allowed) v3
    { source := k0.lot enters fits (off := 400) (n := 104) (by decide) (by decide)
      slices := ⟨key.ptr, word key.bytes.length, word key.cap, sig.ptr,
        word (sig.bytes.length - 1), word sig.cap, s.regs 0, 32, 32, ?_,
        k0.slice_in enters fits (by decide) (item_slice f (env.key_at turn)),
        k0.slice_in enters fits (by decide) (item_dropped f (env.sig_at turn)),
        k0.slice_in enters fits (by decide) ?_⟩ }
    (fun nonzero => ⟨⟨(field 56 _ (by field_mem)).trans (field 32 _ (by field_mem)).symm,
      (field 64 _ (by field_mem)).trans (field 40 _ (by field_mem)).symm,
      (field 72 _ (by field_mem)).trans (field 48 _ (by field_mem)).symm⟩,
      parsed (v0 ▸ nonzero)⟩)
    len (env.key_at turn).2.2.1 (by rw [List.length_dropLast]; omega) (by omega)).bind
    fun w ⟨back, bit, effect⟩ => ?_
  · intro f mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (congrArg (readLE v.mem · _) (at_off _)).trans (k0.holds (_, _, _) (by field_mem))
  · exact ⟨by rw [len]; rfl, by rw [len]; decide, by rw [len]; exact hash.1.reads, hash.2⟩
  have k2 := k.called enters needs.deep effect (of_decide_eq_true rfl) (by decide)
  have k2 := (k2.weaken (more := checkFee) (by omega)).forget
    (l' := passWords c t i j ++ buffers (saved s.mem sp)) fun _ mem => List.mem_append_right _ mem
  exact .done ⟨⟨enters.back back, bit⟩, h.finish k2⟩

/-- The library checks the signature with the record in the frame, for a key
that parses and a signature cache that the needs allow. -/
theorem checked
    (h : Walked p H I sp depth c flags start first t cost (holdWords c t i j key sig kind) s.mem)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C)
    (keyed : Spend.keyParses key.bytes = true)
    (turn : Turn c t.recs i j rec key sig) (run : Runs (here + 3217) sp c.thread s)
    (size : s.regs 3 = 32 ∧ s.regs 1 = 32) (hash : Digested p H sp depth (s.regs 0) msg s.mem)
    (len : msg.length = 32) (room : cost + checkFee ≤ H.room first) :
    Served p lib (fun v => (Runs (here + 3423) sp c.thread v ∧
        (v.regs 0).truncate 8 = Ecdsa.verdict key.bytes sig.bytes.dropLast msg) ∧
      Walked p H I sp depth c flags start first t (cost + checkFee) (passWords c t i j) v.mem)
      s :=
  let ⟨_, _, ecdsa⟩ := needs.check
  let ⟨_, fits, check⟩ := needs.cacheCheck
  checkedBy h env needs check fits ecdsa.dispatch env.cache
    (fun _ => Spend.keyParses_length keyed) turn run size hash len room

/-- From the encoding check of the key to the head of the walk. -/
theorem Asking.judge
    (at_ : Asking p H I sp depth c flags start first t cost i j key sig method s)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C)
    (turn : Turn c t.recs i j rec key sig) (last : sig.bytes.getLast? = some method)
    (fine : Spend.derFault flags sig.bytes = none) (signs : Signs ctx c index start)
    (segwit : c.witness = true → (∃ d, 8 + (600 + d) ≤ depth ∧
      SegwitGiven p lib H d wireFee I ctx c.vm start) ∧ ¬WitnessScriptCode.KeyHash t.code)
    (parses : Spend.Parses t.code) (cached : writerAssert.Cached p H first)
    (room : cost + (fee + (digestCost H hashFee wireFee c t.code.length start + checkFee)) ≤
      H.room first) :
    Served p lib (Moved p H I sp depth c flags ctx start first t script
      (cost + (fee + (digestCost H hashFee wireFee c t.code.length start + checkFee))) i j)
      s := by
  obtain ⟨⟨run, r10⟩, h⟩ := at_
  have user := needs.user
  have code := needs.code
  -- The key.
  refine .block (askKeyEncoding h.paused.begin code user needs.deep run r10)
    fun u ⟨enters, u0, u1⟩ => ?_
  refine (key_checked h env needs enters (of_decide_eq_true rfl) u0 u1
    (of_decide_eq_true rfl)).bind fun v ⟨⟨run, good⟩, h⟩ => ?_
  refine Served.block (askKeyParse h.paused.begin code user needs.deep run good)
    fun w ⟨enters, args⟩ => ?_
  refine (key_parsed h env needs turn enters args (by omega)).bind fun x ⟨⟨run, bit⟩, h⟩ => ?_
  cases ok : Spend.keyParses key.bytes with
  | false =>
    rw [ok] at bit
    refine Served.block (badKey h.paused.begin code run bit) fun y ⟨run, eq⟩ => ?_
    rw [← eq] at h
    exact (h.skip needs turn pass_hold run (by simp)
      (turn.unmatched (.inr fine) (Spend.checkEcdsa_unparsed (.inl ok)))).mono
      fun _ moved => moved.weaken (by omega)
  | true =>
  rw [ok] at bit
  -- The signature hash.
  refine (h.digest env needs signs segwit parses cached run bit (by omega)).bind
    fun z ⟨⟨run, size⟩, hash, h⟩ => ?_
  -- The check.
  refine (checked h env needs ok turn run size hash (Spend.ecdsaMessage _ _ _ _).2 (by omega)).bind
    fun a ⟨⟨run, bit⟩, h⟩ => ?_
  have check := Spend.checkEcdsa_message (ctx := ctx) (code := t.code) (key := key.bytes)
    c.ecdsa last
  unfold Ecdsa.verdict at bit
  rw [← check] at bit
  refine Served.block (judged h.paused.stage.kept code user run turn.first bit)
    fun b ⟨⟨run, regs, used⟩, eq⟩ => ?_
  rw [← eq] at h
  have total : cost + fee + digestCost H hashFee wireFee c t.code.length start + checkFee =
      cost + (fee + (digestCost H hashFee wireFee c t.code.length start + checkFee)) := by
    omega
  rw [total] at h
  have lt := turn.first
  refine .block (h.back code user walk_pass run regs used (by split <;> omega) turn.second)
    fun v head => .done ⟨_, head, ?_⟩
  cases good : ctx.checkEcdsa sig.bytes key.bytes t.code c.version with
  | true => exact turn.matched (.inr fine) good
  | false => exact turn.unmatched (.inr fine) good

end BtcLean.Impl.ISA.X86.Multisig

import BtcLean.Impl.ISA.X86.MultisigParsed

/-!
  # The first pass over a signature in btcd's opcodeCheckMultiSig on x86-64

  The walk checks the encoding of the signature, parses it and puts two marks
  into its record.

  Checked claims:
  * A signature that breaks a DER rule makes the opcode return an error, and
    the Script rule fails too.
  * A signature that does not parse matches no key.
  * The marks keep the result of the parser for the next passes.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Call Item Turn answerFrom marked)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigParse (signatureEncoding_run)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop}
  {C : Word → Prop} {sp rec : Word}
  {depth i j index cost fee hashFee checkFee : Nat} {c : Call} {cur : Cursor}
  {flags : Script.Flags} {ctx : SpendContext} {script : List UInt8} {start first m : Memory}
  {t : Taken} {key sig : Item} {s u : State} {method : UInt8} {kind : BitVec 32} {ok : Bool}

/-- The low byte of a Go bool as a word. -/
private theorem low_byte {x : Word} (bit : x.truncate 8 = (if ok then 1 else 0 : BitVec 8)) :
    x &&& 0xff = if ok then 1 else 0 := by
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte] at bit ⊢ <;> bv_decide

/-- The check of the encoding of a new signature. -/
theorem sig_checked
    (h : Walked p H I sp depth c flags start first t cost (markWords c t i j key sig kind rec) m)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C)
    (turn : Turn c t.recs i j rec key sig)
    (enters : Enters btcdAMD64CheckSignatureEncodingBase (here + 2758) sp c.thread m u)
    (args : u.regs 0 = c.vm ∧ u.regs 3 = sig.ptr ∧ u.regs 1 = word (sig.bytes.length - 1))
    (room : cost + H.charge 24 ≤ H.room first) :
    Served p lib (fun v => (Runs (here + 2758) sp c.thread v ∧
        (v.regs 0 = 0 ↔ Spend.derFault flags sig.bytes = none)) ∧
      Walked p H I sp depth c flags start first t (cost + H.charge 24)
        (markWords c t i j key sig kind rec) v.mem) u := by
  obtain ⟨u0, u3, u1⟩ := args
  obtain ⟨d, fits, checks⟩ := needs.checks
  have k := h.paused.begin
  have f := h.paused.frame
  have k0 := k.entered enters needs.deep
  have at_ := env.source f (k := 0) (n := 4) (by decide)
  rw [show c.vm + BitVec.ofNat 64 0 = c.vm from BitVec.add_zero _] at at_
  have bits := k0.word at_
  have data := item_slice f (env.sig_at turn)
  have used := h.paused.grown.room
  have left := k0.effect.grown.room
  refine (signatureEncoding_run (flags := flags) (sig := sig.bytes)
    (enters.enter k.frame checks.signature fits (by decide) (by decide)) checks le_rfl u1
    (env.sig_at turn).2.2.1 (u0 ▸ k.passes enters fits (by decide) at_)
    (by rw [u0, bits]; exact (env.flags_now needs.user f).2)
    (u3 ▸ k.passes enters fits (by decide) (Reads.source data.span))
    (u3 ▸ k.bytes enters needs.deep (Reads.source data.span) data.bytes) (by omega)).mono
    fun v ⟨back, out, effect⟩ => ?_
  refine ⟨⟨enters.back back, ?_⟩,
    (h.replied enters needs.deep effect (of_decide_eq_true rfl) (by decide)).2⟩
  cases fault : Spend.derFault flags sig.bytes with
  | none =>
    rw [fault] at out
    exact iff_of_true out.1 rfl
  | some broken =>
    rw [fault] at out
    refine iff_of_false (fun zero => ?_) nofun
    exact absurd (out.1.symm.trans zero) (by decide)

/-- The parser reads a new signature. -/
theorem sig_parsed
    (h : Walked p H I sp depth c flags start first t cost (markWords c t i j key sig kind rec) m)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C)
    (turn : Turn c t.recs i j rec key sig)
    (enters : Enters btcdAMD64ECDSASignatureParsesBase (here + 2796) sp c.thread m u)
    (args : u.regs 0 = sig.ptr ∧ u.regs 3 = word (sig.bytes.length - 1) ∧
      u.regs 1 = word sig.cap) (room : cost + fee ≤ H.room first) :
    Served p lib (fun v => (Runs (here + 2796) sp c.thread v ∧ (v.regs 0).truncate 8 =
        (if Spend.signatureParses sig.bytes.dropLast then 1 else 0 : BitVec 8)) ∧
      Walked p H I sp depth c flags start first t (cost + fee)
        (markWords c t i j key sig kind rec) v.mem) u := by
  obtain ⟨u0, u3, u1⟩ := args
  obtain ⟨d, fits, parses⟩ := needs.signatures
  have k := h.paused.begin
  have k0 := k.entered enters needs.deep
  have used := h.paused.grown.room
  have left := k0.effect.grown.room
  have short := (env.sig_at turn).2.2.1
  refine (parses sig.bytes.dropLast u
    (enters.enter k.frame needs.sigCode fits (by decide) (by decide))
    (by rw [u0, u3, u1]
        exact k0.slice_in enters fits (by decide)
          (item_dropped h.paused.frame (env.sig_at turn)))
    (by rw [List.length_dropLast]; omega) (by omega)).mono fun v ⟨back, bit, effect⟩ => ?_
  exact ⟨⟨enters.back back, bit⟩,
    (h.replied enters needs.deep effect (of_decide_eq_true rfl) (by decide)).2⟩

/-- No earlier pass has parsed the signature. -/
theorem Holding.parse
    (at_ : Holding p H I sp depth c flags start first t cost i j rec key sig method s)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C) (canonical : c.back.toNat < 2 ^ 47)
    (turn : Turn c t.recs i j rec key sig) (ne : sig.bytes ≠ [])
    (zero : readLE s.mem (rec + 25) 1 = 0) (room : cost + (H.charge 24 + fee) ≤ H.room first) :
    Served p lib (Parsed p H I sp depth c flags ctx start first t script
      (cost + (H.charge 24 + fee)) i j key sig method) s := by
  obtain ⟨run, regs, r7, r2, ⟨r9, r6⟩, r10, h⟩ := at_
  rw [ite_eq_left zero] at run
  have user := needs.user
  have code := needs.code
  -- The check of the encoding.
  refine .block (askEncoding (flags := flags) h.paused.begin code user needs.deep run r2 r9 r6
    fun m k => env.flags_now user k.frame) fun u ⟨m, k, enters, args⟩ => ?_
  refine (sig_checked (h.finish k) env needs turn enters args (by omega)).bind
    fun v ⟨⟨run, nil⟩, h⟩ => ?_
  by_cases bad : v.regs 0 = 0
  swap
  · refine Served.block (refuse h.paused.stage.kept (by simp) code user canonical (off := 2758) run
      (by simp) bad) fun w ⟨⟨run, nonzero⟩, eq⟩ => .done (.inr (.inr ⟨?_, ?_⟩))
    · rw [← eq] at h
      exact (h.fail run nonzero).weaken (by omega)
    obtain ⟨fault, some'⟩ := Option.ne_none_iff_exists'.mp (mt nil.mpr bad)
    exact ⟨_, turn.refused ne some'⟩
  have fine := nil.mp bad
  -- The parser.
  refine Served.block (askSignature h.paused.begin code user needs.deep run bad)
    fun w ⟨enters, args⟩ => ?_
  refine (sig_parsed h env needs turn enters args (by omega)).bind fun x ⟨⟨run, bit⟩, h⟩ => ?_
  -- The marks.
  have mem := List.mem_of_getElem? turn.record
  refine Served.block (h.paused.markSig (h.tables.blocks rec mem) (h.young rec mem) code user run
    bit) fun y ⟨⟨run, r10⟩, paused, spent, eq⟩ => ?_
  have h : Walked p H I sp depth c flags start first t (cost + (H.charge 24 + fee))
      (markWords c t i j key sig (Legacy.kindOf method) rec) y.mem := by
    rw [← Nat.add_assoc]
    exact ⟨paused, eq ▸ h.tables.mark turn.record turn.sig fine (low_byte bit) (eq ▸ spent),
      h.coded.keep spent (.single (h.coded.clear rec mem)), h.young⟩
  cases ok : Spend.signatureParses sig.bytes.dropLast with
  | false =>
    rw [ok, ite_eq_right (by decide)] at run
    exact (h.skip needs turn (fun q mem => .tail _ (pass_hold q mem)) (off := 2815) run (by simp)
      (turn.unmatched (.inr fine) (Spend.checkEcdsa_unparsed (.inr ok)))).mono
      fun _ moved => .inr (.inl moved)
  | true =>
    rw [ok, ite_eq_left rfl] at run
    exact .done (.inl ⟨fine, ⟨run, r10 ok⟩, h.forget fun _ mem => .tail _ mem⟩)

end BtcLean.Impl.ISA.X86.Multisig

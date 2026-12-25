import BtcLean.Impl.ISA.RV64.MultisigExtra
import BtcLean.Impl.ISA.RV64.MultisigHolding
import BtcLean.Impl.ISA.RV64.MultisigJudged
import BtcLean.Impl.ISA.RV64.MultisigMark
import BtcLean.Impl.ISA.RV64.MultisigParse

/-!
  # The signature of a pair in the walk of btcd's RV64 opcodeCheckMultiSig

  The first pass over a signature checks its encoding and parses it. Later
  passes use the marks in the record.

  Checked claims:
  * A signature that breaks a DER rule makes the opcode return an error, and
    the Script rule fails too.
  * A signature that does not parse matches no key.
  * Otherwise the opcode asks about the key.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Item Call Turn marked marked_changes)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp keys sigs src rec : Word} {depth cap : Nat} {c : Call} {cur : SigParse.Cursor}
  {index e cost more i j : Nat} {flags : Script.Flags} {ctx : SpendContext}
  {script code : List UInt8} {start : Memory} {recs : List Word} {key sig : Item} {s : State}
  {method : UInt8}

/-- The Script flags never set the bit of STRICTENC. -/
theorem flagWord_strict (flags : Script.Flags) : Spend.flagWord flags &&& 2048 = 0 := by
  cases flags
  decide +revert +kernel

/-- The opcode asks about the key, it is at the head of its walk, or it has
returned an error. -/
def Parsed (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (ctx : SpendContext) (start : Memory) (keys sigs : Word)
    (recs : List Word) (src : Word) (cap : Nat) (script code : List UInt8) (cost i j : Nat)
    (key sig : Item) (method : UInt8) (t : State) : Prop :=
  Spend.derFault flags sig.bytes = none ∧
      Asking p H I sp depth c flags start keys sigs recs src cap code cost i j key sig method t ∨
    Passed p H I sp depth c flags ctx start keys sigs recs src cap script code cost i j t

/-- A higher bound on the heap use. -/
theorem Asking.raise
    (h : Asking p H I sp depth c flags start keys sigs recs src cap code cost i j key sig method s)
    (le : cost ≤ more) :
    Asking p H I sp depth c flags start keys sigs recs src cap code more i j key sig method s :=
  { h with memory := h.memory.raise le }

/-- A higher bound on the heap use. -/
theorem Parsed.raise
    (h : Parsed p H I sp depth c flags ctx start keys sigs recs src cap script code cost i j key sig
      method s) (le : cost ≤ more) :
    Parsed p H I sp depth c flags ctx start keys sigs recs src cap script code more i j key sig
      method s := by
  rcases h with ⟨fine, asking⟩ | ⟨next, head, same⟩ | ⟨failed, err⟩
  · exact .inl ⟨fine, asking.raise le⟩
  · exact .inr (.inl ⟨next, head.raise le, same⟩)
  exact .inr (.inr ⟨failed.raise le, err⟩)

/-- An earlier pass has parsed the signature. -/
theorem Holding.known
    (at_ : Holding p H I sp depth c flags start keys sigs recs src cap code cost i j rec key sig
      method s)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (turn : Turn c recs i j rec key sig)
    (ne : readLE s.mem (rec + 25) 1 ≠ 0) :
    CheckedArrives p s (Parsed p H I sp depth c flags ctx start keys sigs recs src cap script code
      cost i j key sig method) := by
  obtain ⟨pc, thread, walk, slice, record, used, -, kind, h⟩ := at_
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc thread walk slice record used kind h ne
  rw [ite_eq_right ne] at pc
  subst pc
  have block := h.tables.blocks rec (List.mem_of_getElem? turn.record)
  obtain ⟨-, fine, bit⟩ :=
    (h.tables.held i rec sig turn.record turn.sig).state.resolve_left ne
  have seat := env.seat h.paused.frame frame
  cases ok : Spend.signatureParses sig.bytes.dropLast with
  | false =>
    rw [ok] at bit
    obtain ⟨u, path, pc1, g1, walk1, used1, mem1⟩ :=
      walkSkip (r := r) seat walk record block.own.read block.align bit
    rw [← mem1] at h
    obtain ⟨v, tail, head⟩ := (h.pick rfl).back env frame pc1 (g1.trans thread) walk1
      (used1.trans used) (Nat.le_of_lt turn.first) turn.second
    exact ⟨v, path.trans tail, .inr (.inl ⟨i, head,
      turn.unmatched (.inr fine) (Spend.checkEcdsa_unparsed (.inr ok))⟩)⟩
  | true =>
    rw [ok] at bit
    obtain ⟨u, path, pc1, link1, sp1, g1, a0, a1, a2, -, mem1⟩ :=
      goodBefore (r := r) seat walk.stack record block.own.read block.align bit
    rw [← mem1] at h kind
    exact ⟨u, path, .inl ⟨fine, pc1, link1, sp1, g1.trans thread, a0.trans walk.engine,
      ⟨a1.trans slice.1, a2.trans slice.2.1⟩, kind, h⟩⟩

/-- The error of the encoding check. -/
theorem Walked.refuse {l : List (Nat × Word)}
    (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost l s.mem)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (pc : s.pc = btcdRV64OpCheckMultiSigBase + 1856) (stack : s.regs 2 = sp)
    (thread : s.regs 27 = c.thread) (link : l.lookup 0 = some c.back)
    (outer : l.lookup 600 = some c.outer) (bad : s.regs 10 ≠ 0) :
    CheckedArrives p s (Failed p H I sp depth c start cost) := by
  obtain ⟨_, r, m⟩ := s
  dsimp only at h pc stack thread bad
  subst pc
  obtain ⟨⟨_, r1, m1⟩, path, pc1, regs1, mem1⟩ := refuseEncoding (r := r) (env.seat h.paused.frame
    frame) bad
  dsimp only at pc1 regs1 mem1
  subst pc1 regs1 mem1
  obtain ⟨u, tail, pc2, sp2, g2, tag, -, mem2⟩ := OpCheckSig.returns_arrive
    (leaveEncoding (r := r1) (env.seat h.paused.frame frame) stack
      (by simpa [word] using h.paused.words.get link) frame.even)
  refine ⟨u, path.trans tail, pc2, sp2, g2.trans thread, ?_, by rw [tag]; exact bad, ?_, ?_⟩
  · rw [mem2]
    exact h.paused.words.get outer
  · rw [mem2]
    exact h.paused.frame
  rw [mem2]
  exact h.paused.grown

/-- No earlier pass has parsed the signature. -/
theorem Holding.parse
    (at_ : Holding p H I sp depth c flags start keys sigs recs src cap code cost i j rec key sig
      method s)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (turn : Turn c recs i j rec key sig)
    (ne : sig.bytes ≠ []) (zero : readLE s.mem (rec + 25) 1 = 0)
    (total : cost + (H.charge 24 + V.fee) ≤ more) (room : more ≤ H.room start)
    (boxes : Boxes p lib H) (parses : Ecdsa.Parses p lib H V) :
    Served p lib (Parsed p H I sp depth c flags ctx start keys sigs recs src cap script code
      more i j key sig method) s := by
  obtain ⟨pc, thread, walk, slice, record, used, der, kind, h⟩ := at_
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc thread walk slice record used der kind h zero
  rw [ite_eq_left zero] at pc
  subst pc
  have mem := List.mem_of_getElem? turn.record
  have away := h.tables.away rec mem
  -- The check of the encoding.
  refine .block (askEncoding (r := r) (env.seat h.paused.frame frame) walk.stack walk.engine record
    (env.flags_now h.paused.frame) (flagWord_strict flags))
    fun u ⟨pc1, link1, sp1, g1, a0, a1, a2, _, mem1⟩ => ?_
  have h1 := h.puts (q := (296, rec) :: holdWords c keys sigs src cap code.length i j key sig)
    frame mem1 rfl rfl
  have kind1 : readLE u.mem (sp + 84) 4 = method.toBitVec.zeroExtend 64 := by
    rw [mem1]
    exact (Segwit.puts_old (off := 84) (n := 4) rfl).trans kind
  refine (signature_checked env frame h1 rfl (env.sig_at turn) pc1 link1 (by decide) sp1
    (g1.trans thread) a0 ⟨a1.trans der.1, a2.trans der.2.1⟩ (by omega) boxes).bind
    fun ⟨_, r2, m2⟩ ⟨⟨⟨pc2, sp2, g2⟩, h2, spent2⟩, nil⟩ => ?_
  change Served p lib _ _
  have kind2 := (h1.byte (off := 84) (n := 4) spent2 (by decide) (by decide)).trans kind1
  dsimp only at pc2 sp2 g2 h2 spent2 nil kind2
  cases fault : Spend.derFault flags sig.bytes with
  | some broken =>
    refine .block ((h2.raise (more := more) (by omega)).refuse env frame pc2 sp2 g2 rfl rfl
      fun no => by rw [nil.mp no] at fault; cases fault)
      fun v failed => .done (.inr (.inr ⟨failed, _, turn.refused ne fault⟩))
  | none =>
  subst pc2
  -- The parser.
  refine .block (askSignature (r := r2) (env.seat h2.paused.frame frame) sp2 (nil.mpr fault)
    (h2.paused.words.get rfl) (h2.paused.words.get rfl) (h2.paused.words.get rfl))
    fun v ⟨pc3, link3, sp3, g3, b0, b1, b2, mem3⟩ => ?_
  rw [← mem3] at h2 kind2
  refine (signature_parsed env frame h2 rfl (env.sig_at turn) pc3 link3 (by decide) sp3
    (g3.trans g2) ⟨b0, b1, b2⟩ (by omega) parses).bind
    fun ⟨_, r4, m4⟩ ⟨⟨⟨pc4, sp4, g4⟩, h4, spent4⟩, bit⟩ => ?_
  change Served p lib _ _
  have kind4 := (h2.byte (off := 84) (n := 4) spent4 (by decide) (by decide)).trans kind2
  dsimp only at pc4 sp4 g4 h4 spent4 bit kind4
  subst pc4
  have seat := env.seat h4.paused.frame frame
  have block := h4.tables.blocks rec mem
  have at4 : readLE m4 (sp + 296) 8 = rec := h4.paused.words.get rfl
  have marks := (h4.mark (bit := if Spend.signatureParses sig.bytes.dropLast then 1 else 0) rfl
    turn.record turn.sig fault rfl).pick
    (q := holdWords c keys sigs src cap code.length i j key sig) rfl
  cases ok : Spend.signatureParses sig.bytes.dropLast with
  | false =>
    rw [ok] at bit marks
    refine .block (badSignature (r := r4) seat sp4 (kept_of (h4.pick rfl).paused.words) at4
      block.own.write block.align away bit) fun w ⟨pc5, g5, walk5, used5, mem5⟩ => ?_
    have h5 : Walked p H I sp depth c flags start keys sigs recs src cap code
        (cost + H.charge 24 + V.fee) (holdWords c keys sigs src cap code.length i j key sig)
        w.mem := by
      rw [mem5]
      exact marks
    refine .block ((h5.pick rfl).back env frame pc5 (g5.trans g4) walk5 used5
      (Nat.le_of_lt turn.first) turn.second) fun x head => .done (.inr (.inl ⟨i,
        head.raise (by omega), turn.unmatched (.inr fault) (Spend.checkEcdsa_unparsed (.inr ok))⟩))
  | true =>
    rw [ok] at bit marks
    refine .block (goodSignature (r := r4) seat sp4 (h4.paused.words.get rfl)
      (h4.paused.words.get rfl) (h4.paused.words.get rfl) (h4.paused.words.get rfl) at4
      block.own.write block.align away bit) fun w ⟨pc5, link5, sp5, g5, d0, d1, d2, _, mem5⟩ => ?_
    have h5 : Walked p H I sp depth c flags start keys sigs recs src cap code
        (cost + H.charge 24 + V.fee) (holdWords c keys sigs src cap code.length i j key sig)
        w.mem := by
      rw [mem5]
      exact marks
    refine .done (.inl ⟨fault, pc5, link5, sp5, g5.trans g4, d0, ⟨d1, d2⟩, ?_,
      h5.raise (by omega)⟩)
    rw [mem5]
    exact ((marked_changes (bit := 1)).read (.single (away.field 84 4 (by decide)))).trans kind4

end BtcLean.Impl.ISA.RV64.Multisig

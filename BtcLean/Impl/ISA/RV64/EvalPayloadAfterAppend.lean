import BtcLean.Impl.ISA.RV64.EvalPayloadPair

/-!
  # The RV64 interpreter state after a second stack insertion

  The stack helper restores the second call's saved registers
  before the interpreter checks the new depth. The cursor already
  points past both encodings. The current opcode index is still one.

  Checked claims:
  * The reader result, counters, references, guard and saved words
    survive the full second insertion and its release.
  * The interpreter, stack-limit reciprocal and sized delete entry
    are mapped at the actual return address.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap : Memory} {s t u v : State} {cap n k : Nat}
  {token item : Script.Token} {op next : UInt8} {tail rest suffix bytes : List UInt8}

/-- State at the linked depth check following a second insertion.
The reader still owns its storage and no cleanup has run yet. -/
structure AfterAppend (p : Permissions) (live : Word → Prop)
    (base sp guard canary cursor stop : Word) (r : Nat → Word)
    (item : Script.Token) (m : Memory) (v : State) : Prop where
  /-- The linked copy returns directly to the interpreter. -/
  pc : v.pc = base + 1376
  /-- The restored link names this same return site. -/
  link : v.regs 1 = base + 1376
  /-- The caller's live register values are restored. -/
  held : Live r sp v.regs
  /-- The active script version is BASE. -/
  version : v.regs 22 = 0
  /-- The current opcode is the second one. -/
  index : v.regs 23 = 1
  /-- Both pushes execute with no false branch. -/
  active : v.regs 24 = -1
  /-- The end register still names the script end. -/
  endReg : v.regs 27 = stop
  /-- The three reader references still identify their caller slots. -/
  refs : References v.mem sp
  /-- No conditional is open. -/
  depth : readLE v.mem (sp + 96) 8 = 0
  /-- Neither push has charged an opcode. -/
  count : readLE v.mem (sp + 72) 8 = 0
  /-- The policy word has kept the original bit. -/
  minimal : readLE v.mem (sp + 112) 8 = r 12 &&& 64
  /-- The opcode slot contains the second push encoding. -/
  opcode : readLE v.mem (sp + 204) 4 = word item.opcode.toNat
  /-- The cursor has advanced by the entire second encoding. -/
  position : readLE v.mem (sp + 208) 8 = cursor + word item.byteSize
  /-- The alternate stack has no backing allocation. -/
  alt : readLE v.mem (sp + 336) 8 = 0
  /-- The alternate stack has zero length. -/
  last : readLE v.mem (sp + 344) 8 = 0
  /-- Live external reads see only the initial interpreter writes. -/
  prior : CopiedReads live r sp m v.mem
  /-- The canary and its pointer survive all earlier writes. -/
  check : Canary p v.mem base sp guard canary r
  /-- The save area retains the original caller and canary. -/
  saved : ∃ before, Saved before sp canary r ∧ ∀ off : Word, 1624 ≤ off.toNat →
    off.toNat + 8 ≤ 1744 → readLE v.mem (sp + off) 8 = readLE before (sp + off) 8
  /-- The interpreter remains mapped. -/
  image : Text.Mapped base coreRV64EvalScript v.mem
  /-- The limit check sees the original reciprocal. -/
  inv : Text.Mapped (base + 0x2ab478#64) coreRV64InverseThree v.mem
  /-- The reciprocal remains readable. -/
  read : DataAccess p.readable (base + 0x2ab478#64) 8
  /-- The reader's sized delete entry remains mapped for cleanup. -/
  del : Text.Mapped (base + 0x20e1ae) coreRV64SizedDelete v.mem
  /-- The sized delete entry remains executable. -/
  fetch : TextAccess p (base + 0x20e1ae) coreRV64SizedDelete.size

/-- The exact post-insertion interpreter fields follow from the
checked call, the linked return and the protected live reads. -/
theorem afterAppend
    (prog : Program p m base sp guard canary r data stop (op :: tail))
    (env : Inputs p live m base sp guard data (op :: tail).length)
    (copy : Eval.Copy.Inputs p live m r base sp guard canary)
    (del : GetOp.deletePC (base + 0xa50a) = base + 0x20e1ae)
    (parse : Script.Token.read next rest = some (item, suffix))
    (path : ReachedAppend p live response base fn sp buf fresh ptr dest bytes.length
      item.data.length ⟨base, r, m⟩ t)
    (state : ReadBack p live base sp guard canary cursor stop dest fresh ptr cap
      r bytes (next :: rest) m t)
    (steps : CheckedTrace p t u)
    (site : NextCopy base sp stop cursor dest fresh cap r item t.mem u)
    (via : ViaAppend p (appending live ptr dest bytes.length cap) response base fn sp
      fresh dest array addr item.data.length u v)
    (grown : StackCopy.Grown (appending live ptr dest bytes.length cap) u.regs (sp + -112)
      fresh array addr 1 u.mem item.data v)
    (keep : Eval.Copy.Kept live sp (r 10) u.mem v.mem) :
    AfterAppend p live base sp guard canary cursor stop r item m v := by
  obtain ⟨_, _, _, _, _, _, refs, depth, count, minimal, alt, last, outcome, _, _, _, prior,
    check, saved, save, words⟩ := state
  obtain ⟨_, link, ⟨top, gp, tp, stack, obj, err⟩, _, _, _, ver, index, flag, endReg,
    pos, _, same⟩ := site
  obtain ⟨pc, ⟨ra, st, g, th, _, stk, script, error, _, _, version, idx, active, _, _,
    finish⟩, _⟩ := grown
  rw [ReadResult, Scan.read, parse] at outcome
  have slot := Eval.Copy.slot keep copy.reserved
  have field (off : Word) (hi : off.toNat + 8 ≤ 1744) :
      readLE v.mem (sp + off) 8 = readLE t.mem (sp + off) 8 := by
    rw [slot off hi, same]
  have reads : CopiedReads live r sp m v.mem := by
    intro a n span low high head
    rw [keep _ _ span low head, same]
    exact prior _ _ span low high head
  obtain ⟨rd, value, gap, sep, valid, key, outside, away⟩ := check
  have cell := copy.copy.cell.2.2
  have inv := copy.copy.inv
  have safe := copy.inv
  simp only [BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at cell inv safe
  obtain ⟨span, destroy, ex⟩ := env.release
  rw [del] at span destroy ex
  refine ⟨pc.trans link, ra.trans link,
    ⟨st.trans top, g.trans gp, th.trans tp, stk.trans stack, script.trans obj, error.trans err⟩,
    version.trans ver, idx.trans index, active.trans flag, finish.trans endReg,
    ?_, (field _ (by decide)).trans depth, (field _ (by decide)).trans count,
    (field _ (by decide)).trans minimal, ?_, (slot _ (by decide)).trans pos,
    (field _ (by decide)).trans alt, (field _ (by decide)).trans last, reads,
    ⟨rd, ?_, gap, sep, valid, ?_, outside, away⟩,
    ⟨saved, save, fun off lo hi => (field off hi).trans (words off lo hi)⟩,
    via.mapped (path.mapped steps prog.ready.text prog.ready.exec copy.reserved.image)
      prog.ready.exec (appendPrior _ _ _ _ copy.reserved.image),
    reads.mapped copy.factor inv.2.2 safe copy.reserved.factor inv.1, inv.2.1,
    via.mapped (path.mapped steps destroy ex span) ex (appendPrior _ _ _ _ span), ex⟩
  · simp (disch := decide) only [References, field]
    exact refs
  · have opcode := keep _ _ (env.caller.field 204 4 (by decide))
      ((belowReader sp).field 204 4 (by decide)) (copy.reserved.away.field 204 4 (by decide))
    rw [same] at opcode
    exact opcode.trans outcome.2.1
  · rw [keep _ _ copy.cell cell copy.reserved.cell, same]
    exact value
  · rw [keep _ _ env.key copy.copy.key.2.2.2.1 copy.copy.key.2.2.2.2, same]
    exact key

end BtcLean.Impl.ISA.RV64.Eval.Payload

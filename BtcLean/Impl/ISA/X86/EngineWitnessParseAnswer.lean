import BtcLean.Impl.ISA.X86.EngineWitnessParseEffect

/-!
  # Inputs and results of the two x86-64 parser services

  Checked claims:
  * The ABI exposes both the selected bytes and the concrete call.
  * Both responses retain the pushed address, original stack frame,
    argument spill and memory above the permitted scratch.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {scratch : Memory} {site link : Word} {image : Array (BitVec 8)}
  {bytes : List UInt8} {accepted : Bool}

/-- A parser request reads the actual slice at the linked primitive,
with access to the link, argument word and lower stack. -/
def ParseRequest (t : State) (site : Word) (image : Array (BitVec 8)) (link : Word)
    (bytes : List UInt8) : Prop :=
  t.pc = site ∧ Loaded live old t.mem site image (UserSpan permissions.executable site image.size) ∧
    t.regs 4 = valueFrame + 48 ∧ readLE t.mem (t.regs 4) 8 = link ∧
    UserSpan permissions.readable (t.regs 4) 8 ∧
    UserSpan permissions.writable (t.regs 4 + 8) 8 ∧
    UserSpan permissions.writable 0x7000 (shaScratch (t.regs 4)) ∧
    t.regs 3 = word bytes.length ∧ UserSpan permissions.readable (t.regs 0) bytes.length ∧
    (∀ j (hj : j < bytes.length), t.mem (t.regs 0 + word j) = bytes[j].toBitVec)

/-- The measured response and its externally observable effects. -/
structure ParseAnswer (scratch : Memory) (t u : State) (accepted : Bool) : Prop where
  /-- This state is produced by the response on this incoming call. -/
  response : parseReply scratch t = some u
  /-- Execution resumes from the actual link. -/
  pc : u.pc = readLE t.mem (t.regs 4) 8
  /-- The normal return consumes one stack word. -/
  stack : u.regs 4 = valueFrame + 56
  /-- The nonvolatile registers retain their values. -/
  abi : u.regs 5 = t.regs 5 ∧ u.regs 14 = t.regs 14 ∧ u.fsBase = t.fsBase ∧
    u.regs 46 = t.regs 46 ∧ u.regs 47 = t.regs 47
  /-- The caller inspects AL. -/
  result : (u.regs 0).truncate 8 = if accepted then 1 else 0
  /-- The single spilled argument is the original data pointer. -/
  spill : readLE u.mem (t.regs 4 + 8) 8 = t.regs 0
  /-- The pushed return word itself remains intact. -/
  retained : readLE u.mem (t.regs 4) 8 = readLE t.mem (t.regs 4) 8
  /-- Only private scratch and the spill can differ from incoming memory. -/
  frame : Framed t.mem u.mem 0x7000 (parseScratch + 16)

private theorem resumed (s : State) (r : Word) (m : Memory) : (resume s r m).mem = m := rfl

/-- Each recognized reply supplies the parser result and the same ABI
for arbitrary lower stack bytes. -/
theorem parseAnswer (top : t.regs 4 = valueFrame + 48)
    (reply : parseReply scratch t =
      some (resume t (parseBit accepted) (parseEffect scratch t))) :
    ∃ u, ParseAnswer scratch t u accepted := by
  let answer := resume t (parseBit accepted) (parseEffect scratch t)
  have mem : answer.mem = parseEffect scratch t := resumed _ _ _
  refine ⟨answer, reply, rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · change t.regs 4 + 8 = valueFrame + 56
    rw [top]
    rfl
  · cases accepted <;> rfl
  · rw [mem, parsePointer top]
  · rw [mem, top]
    exact parseKeep top (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
  rw [mem]
  exact parseFrame top

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

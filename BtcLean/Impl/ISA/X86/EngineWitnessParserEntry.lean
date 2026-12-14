import BtcLean.Impl.ISA.X86.EngineWitnessParserInputs

/-!
  # The selected x86-64 CHECKSIG byte parser entry

  Checked claims:
  * The checked trace reaches the actual signature and key parser, with
    both parameter slices and the original engine as live arguments.
  * The handler has not parsed a key, signature or hash type yet.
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

variable {body : TxBody} {input : TxIn}

/-- The two parser calls preserve every loaded byte outside private frames. -/
theorem ParserPath.kept (route : ParserPath v out) :
    Core.Heap.Preserved live old 296 v.mem out.mem :=
  fun a n span away => route.2.2 _ _ (outside (by decide) (by decide) span away)

/-- The same constructor fields survive both prologues. -/
theorem ParserPath.fixed (route : ParserPath v out)
    (held : FromConstructor m i sig h v.mem) : FromConstructor m i sig h out.mem := by
  apply held.after
  intro a n read
  exact route.2.2 _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

/-- The reached state before inspecting the signature or parsing the key. -/
structure ParserEntry (m : Memory) (body : TxBody) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) (s v out : State) : Prop where
  /-- The original engine accompanies this transaction. -/
  context : VerifierContext m body i sig h signature key s v
  /-- Both calls reach the next parser with the same arguments. -/
  path : ParserPath v out
  /-- The byte parser's first instruction is next. -/
  pc : out.pc = btcdAMD64ParseBaseSigAndPubkeyBase
  /-- The stack, frame and thread registers have the expected values. -/
  regs : out.regs 4 = parserFrame ∧ out.regs 5 = parserFrame + 64 ∧ out.regs 14 = 0x6000
  /-- The stack guard is unchanged. -/
  guard : readLE out.mem (0x6000 + 16) 8 = 0x7000
  /-- The two nonempty slices refer to the original scriptSig payloads. -/
  keyBytes : ParserSlice out.mem (out.regs 0) (out.regs 3) key.data
  /-- The initial signature slice still includes its final hash-type byte. -/
  sigBytes : ParserSlice out.mem (out.regs 7) (out.regs 6) signature.data
  /-- The original CHECKSIG call supplies the same receiver. -/
  engine : out.regs 9 = window 0
  /-- The parser runs with no script verification flags set. -/
  flags : readLE out.mem (out.regs 9 + 0) 4 = 0
  /-- The engine still contains the represented transaction. -/
  transaction : TxFixture.BodyAt out.mem (out.regs 9 + 8) i body
  /-- The active index is the locking script. -/
  current : readLE out.mem (out.regs 9 + 152) 8 = 1
  /-- Each fixed field retains its value from the caller. -/
  fixed : FromConstructor m i sig h out.mem
  /-- The installed data outside private frames survives the parser calls. -/
  kept : Core.Heap.Preserved live old 296 m out.mem
  /-- All six linked methods remain mapped and executable. -/
  code : ∀ {base : Word} {bytes : Array (BitVec 8)} (j : Nat),
    verifierImages[j]? = some (.image base bytes) →
    Loaded live old out.mem base bytes (UserSpan permissions.executable base bytes.size)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

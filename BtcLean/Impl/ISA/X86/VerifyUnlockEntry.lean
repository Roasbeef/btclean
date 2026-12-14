import BtcLean.Impl.ISA.X86.VerifyUnlockPass
import BtcLean.Impl.ISA.X86.VerifySplitReady

/-!
  # Entry resources for a populated x86-64 scriptSig

  The first and second script objects can have independent lengths,
  storage representations and backing addresses. Both use the same
  loaded interpreter and disjoint scratch.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary move fresh ptr buf data stop ret array address : Word}
  {live remaining : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8}

/-- The two script records and read access at VerifyScript entry,
with flags clear. The service contract applies at a reached first call. -/
structure UnlockEntry (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (bias move sp low fs canary src endSig data stop : Word)
    (r : Nat → Word) (f : Flags) (m : Memory) (program bytes : List UInt8)
    (tokens : List Script.Token) : Prop where
  /-- Both interpreters and their guards are loaded. -/
  ctx : Context p m bias sp fs (r 9) canary
  /-- The verifier can initialize its witness argument. -/
  warm : WitnessReady p m bias sp
  /-- The entry stack pointer selects the caller frame. -/
  stack : r 4 = sp + 2632
  /-- The machine flags word is zero. -/
  off : r 1 = 0
  /-- The first script object represents scriptSig. -/
  unlock : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 7) src endSig program
  /-- Its object and bytes stay live outside the helper scratch. -/
  sigObject : Span live (r 7) 32 ∧ DisjointRead low 136 (r 7) 32
  /-- Its encoded bytes are readable and protected. -/
  sigBytes : Span live src program.length ∧ DisjointRead low 136 src program.length ∧
    UserSpan p.readable src program.length
  /-- The second script object represents the spent locking script. -/
  lock : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop bytes
  /-- The locking object survives helper calls. -/
  pkObject : Span live (r 6) 32 ∧ DisjointRead low 136 (r 6) 32
  /-- Its encoded bytes are readable and protected. -/
  pkBytes : Span live data bytes.length ∧ DisjointRead low 136 data bytes.length ∧
    UserSpan p.readable data bytes.length
  /-- The reader remains available for both calls. -/
  reader : Span live (bias + coreAMD64EvalScriptBase + 0xd3b0)
    TokenizerImages.coreAMD64GetOp.size
  /-- Both invocations have caller and allocator resources. -/
  res : Zero p live remaining m bias sp low fs canary r
  /-- The locking call reuses initialized verifier guards. -/
  guards : SavedGuards live bias low
  /-- The reader scratch stays outside all owned allocations. -/
  scratch : Span live low 136
  /-- Only reached requests of the unlocking interpreter need replies. -/
  runtime : UnlockRuntime p live response bias move sp low fs canary src endSig r f m
    program tokens

end BtcLean.Impl.ISA.X86.Verify

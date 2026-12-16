import BtcLean.Impl.ISA.X86.EngineWitnessSigningVersionAt
import BtcLean.Impl.ISA.ShaStreamWrite

/-!
  # The SHA writer boundary

  Checked claims:
  * The actual version dispatch supplies a well-formed writer
    request using its two real argument registers and loaded method.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}


/-- A writer service requires a linked method and return, readable
input, writable receiver, available stack, and the old hash stream. -/
structure ShaWriteRequest (p : Permissions) (link : Word) (prior payload : List UInt8)
    (s : State) : Prop where
  /-- The call enters the measured Write method. -/
  pc : s.pc = btcdAMD64ShaWriteBase
  /-- The method image is mapped and executable. -/
  code : Loaded live old s.mem btcdAMD64ShaWriteBase btcdAMD64ShaWrite
    (UserSpan p.executable btcdAMD64ShaWriteBase btcdAMD64ShaWrite.size)
  /-- The call stack contains the expected return address. -/
  saved : readLE s.mem (s.regs 4) 8 = link
  /-- That word lies in readable memory. -/
  pop : UserSpan p.readable (s.regs 4) 8
  /-- The current goroutine is the caller's one. -/
  thread : s.regs 14 = 0x6000
  /-- The actual stack limit is the installed guard. -/
  guard : readLE s.mem (s.regs 14 + 16) 8 = 0x7000
  /-- The guard word is readable. -/
  check : UserSpan p.readable (s.regs 14 + 16) 8
  /-- The callee's 80-byte prologue fits without stack growth. -/
  room : 0x7000 + 80 ≤ (s.regs 4).toNat
  /-- The four spill positions lie in the stack reservation. -/
  bound : (s.regs 4).toNat + 40 ≤ 0x9000
  /-- The lower stack is available for arbitrary private writes. -/
  scratch : UserSpan p.writable 0x7000 (shaScratch (s.regs 4))
  /-- The input spill words lie above the protected link. -/
  spills : UserSpan p.writable (s.regs 4 + 8) 32
  /-- The receiver is the caller's allocated hash record. -/
  receiver : s.regs 0 = hashPtr
  /-- The installed 120-byte digest is readable. -/
  load : UserSpan p.readable (s.regs 0) 120
  /-- The installed 120-byte digest is writable. -/
  store : UserSpan p.writable (s.regs 0) 120
  /-- The reached source is readable for exactly the measured count. -/
  read : UserSpan p.readable (s.regs 3) (s.regs 1).toNat
  /-- The requested count fits its slice. -/
  count : (s.regs 1).toNat ≤ (s.regs 7).toNat
  /-- The digest update cannot overwrite its source. -/
  separate : DisjointRead hashPtr 120 (s.regs 3) (s.regs 1).toNat
  /-- No private stack write aliases the source. -/
  lower : DisjointRead 0x7000 (shaScratch (s.regs 4)) (s.regs 3) (s.regs 1).toNat
  /-- No argument spill aliases the source. -/
  upper : DisjointRead (s.regs 4 + 8) 32 (s.regs 3) (s.regs 1).toNat
  /-- The prior digest encodes the prefix already consumed. -/
  input : ShaStream.At s.mem (s.regs 0) prior
  /-- The actual pointer and length provide the next bytes. -/
  argument : ShaReply.argument s.mem (s.regs 3) (s.regs 1) = payload
  /-- The new total count fits its stored unsigned word. -/
  fits : prior.length + payload.length < 2 ^ 64

/-- The first dispatch reaches the mapped method and all its
permissions from the checked call and the two earlier grants. -/
theorem VersionAt.request {v : UInt32} (state : VersionAt method v q d) :
    ShaWriteRequest (hashAccess permissions) (btcdAMD64TxEncodeBodyBase + 139)
      [] (Codec.encode v) d := by
  obtain ⟨sp, _, thread, _⟩ := state.call.caller
  obtain ⟨receiver, src, count, cap⟩ := state.call.args
  refine ⟨state.call.pc, state.methods.shaWrite, ?_, ?_, thread, ?_, ?_, ?_, ?_, ?_,
    ?_, receiver, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ShaStream.At.of_initial state.initial,
    state.argument, ?_⟩
  · rw [sp]
    exact state.saved.1
  · rw [sp]
    exact readable (by decide)
  · rw [thread]
    exact state.guard
  · rw [thread]
    exact readable (by decide)
  · rw [sp]; decide
  · rw [sp]; decide
  · rw [sp]
    exact writable (by decide) (by decide)
  · rw [sp]
    exact writable (by decide) (by decide)
  · rw [receiver]
    exact readable (by decide)
  · rw [receiver]
    exact hashSpace.2.2.1
  · rw [count]
    exact state.read
  · rw [count, cap]; decide
  · rw [src, count]
    exact separate (by decide) (by decide) (by decide)
  · rw [sp, src, count]
    exact separate (by decide) (by decide) (by decide)
  · rw [sp, src, count]
    exact separate (by decide) (by decide) (by decide)
  have size : (Codec.encode v).length = 4 := encodeBitVecLE_length _ _
  rw [size]; decide

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

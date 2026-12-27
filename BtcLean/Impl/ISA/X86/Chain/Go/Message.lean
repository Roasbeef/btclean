import BtcLean.Impl.ISA.RV64.Chain.Go.TxAt
import BtcLean.Impl.ISA.Symbolic.ByteStrings
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # The closures that write a message to a hash function of btcd on x86-64

  A caller of `DoubleHashRaw` passes a closure that writes the message. The first
  word of a closure is the address of its code. The next words are the variables
  that it uses. The addresses are those of the linked binary.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given TxAt)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Serialize (Codec)
open Wide

/-- The closure at `c` writes this message. It and the memory of the message lie
in the ranges `l` or among the inputs. -/
inductive Message (G : Program) (S : Given) (m : Memory) (l : List (Word × Nat)) (c : Word) :
    List UInt8 → Prop
  /-- The two hashes of `HashMerkleBranches`, which lie in one array. -/
  | branches (d : Word) (bytes : List UInt8) (code : readLE m c 8 = 0x7b4dc0#64)
    (ptr : readLE m (c + 8#64) 8 = d) (size : bytes.length = 64)
    (shown : Shown (reads G.p) 8 (c, 16)) (data : Shown (reads G.p) 1 (d, 64))
    (use : Covered [(c, 16), (d, 64)] l) (value : Symbolic.Bytes m d bytes) :
    Message G S m l c bytes
  /-- The bytes in `Tx.Hash` from which the witnesses have been cut out. -/
  | raw (d : Word) (bytes : List UInt8) (code : readLE m c 8 = 0x77ac20#64)
    (ptr : readLE m (c + 8#64) 8 = d)
    (size : readLE m (c + 16#64) 8 = BitVec.ofNat 64 bytes.length) (small : bytes.length < 2 ^ 32)
    (shown : Shown (reads G.p) 8 (c, 32)) (data : Shown (reads G.p) 1 (d, bytes.length))
    (use : Covered [(c, 32), (d, bytes.length)] l) (value : Symbolic.Bytes m d bytes) :
    Message G S m l c bytes
  /-- A transaction without its witness, by the method `SerializeNoWitness`. -/
  | stripped (tx : Tx) (code : readLE m c 8 = 0x771920#64)
    (shown : Shown (reads G.p) 8 (c, 16)) (use : Covered [(c, 16)] l)
    (at_ : TxAt G.base S (readLE m (c + 8#64) 8) tx) : Message G S m l c (Codec.encode tx.body)
  /-- The stored bytes in `Tx.Hash`. The closure knows the structure `btcutil.Tx`, whose
  slice is at the distance 40. -/
  | boxed (b d : Word) (bytes : List UInt8) (code : readLE m c 8 = 0x77abc0#64)
    (ptr : readLE m (c + 8#64) 8 = b) (data : readLE m (b + 40#64) 8 = d)
    (size : readLE m (b + 48#64) 8 = BitVec.ofNat 64 bytes.length) (small : bytes.length < 2 ^ 32)
    (shown : Shown (reads G.p) 8 (c, 16)) (box : Shown (reads G.p) 8 (b + 40#64, 24))
    (text : Shown (reads G.p) 1 (d, bytes.length))
    (use : Covered [(c, 16), (b + 40#64, 24), (d, bytes.length)] l)
    (value : Symbolic.Bytes m d bytes) : Message G S m l c bytes
  /-- A transaction with its witness, by the method `Serialize`. -/
  | full (tx : Tx) (code : readLE m c 8 = 0x7718c0#64)
    (shown : Shown (reads G.p) 8 (c, 16)) (use : Covered [(c, 16)] l)
    (at_ : TxAt G.base S (readLE m (c + 8#64) 8) tx) : Message G S m l c (Codec.encode tx)

end BtcLean.Impl.ISA.X86.Go

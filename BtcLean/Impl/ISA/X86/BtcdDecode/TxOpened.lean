import BtcLean.Impl.ISA.RV64.Decode.ArenaStart
import BtcLean.Impl.ISA.X86.BtcdDecode.TxState
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The state behind the start of btcd's transaction reader on x86-64

  The arguments are in their slots and the script buffer is empty.

  Checked claims: `TxOpened` states what the start of the function leaves.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.RV64.Decode (Arena arenaRanges Inside)
open BtcLean.Impl.ISA.X86.Go Wide

/-- The function started with the registers `r` and the memory `m`. The rest of it
starts at `m'`, behind the reset of the script buffer `t`. -/
structure TxOpened (G : Program) (S : Given) (r : Nat → Word) (m m' : Memory) (s t : Arena)
    (ws : List (Word × Nat)) (cost cost' spare k : Nat) (f : Word) (bs : List UInt8)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- Bytes in use stay in use, except for the script buffer. -/
  live : ∀ x, G.heap.live m x → Outside (arenaRanges s) x → G.heap.live m' x
  /-- The heap has room for the rest. -/
  room : G.heap.room m + cost' ≤ G.heap.room m' + cost
  /-- The rest writes its own ranges and the script buffer. -/
  writes : Inside ws ((txFrame r :: txRanges r) ++ arenaRanges s)
  /-- The function runs. -/
  state : TxState G S r ⟨r 4, ws, cost', m'⟩ f 64 spare k [] heap t bs
  /-- The script buffer is empty. -/
  empty : t.used = 0
  /-- The registers and the slots of the frame. -/
  mid : Midway G 488 r m u heap
  /-- The return address is the same for the rest. -/
  linked : readLE m' (r 4) 8 = readLE m (r 4) 8
  /-- The methods of the reader. -/
  u3 : u 3 = bufferReaderTable
  /-- The reader. -/
  u1 : u 1 = r 1
  /-- The scratch buffer. -/
  u8 : u 8 = r 8
  /-- Its capacity. -/
  u10 : u 10 = 8#64

end BtcLean.Impl.ISA.X86.BtcdDecode

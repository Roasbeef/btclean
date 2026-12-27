/-!
  # SipHash-2-4

  Bitcoin Core picks the bucket of an outpoint in its hash tables with SipHash-2-4 and a
  secret key. No consensus rule depends on the function. The proofs about the machine
  code only need that the program computes one fixed function, and this module says which.

  The message is a list of words of 64 bits. The last one also contains the length of
  the message in bytes, as the padding of the algorithm asks.
-/

namespace BtcLean.SipHash

/-- The four words of the state. -/
structure State where
  /-- The word `v0`. -/
  v0 : BitVec 64
  /-- The word `v1`. -/
  v1 : BitVec 64
  /-- The word `v2`. -/
  v2 : BitVec 64
  /-- The word `v3`. -/
  v3 : BitVec 64

/-- One round. -/
def State.round (s : State) : State :=
  let a := s.v0 + s.v1
  let b := s.v1.rotateLeft 13 ^^^ a
  let c := s.v2 + s.v3
  let d := s.v3.rotateLeft 16 ^^^ c
  let e := a.rotateLeft 32 + d
  let f := c + b
  ⟨e, b.rotateLeft 17 ^^^ f, f.rotateLeft 32, d.rotateLeft 21 ^^^ e⟩

/-- The state for a key. -/
def start (k0 k1 : BitVec 64) : State :=
  ⟨k0 ^^^ 0x736f6d6570736575, k1 ^^^ 0x646f72616e646f6d, k0 ^^^ 0x6c7967656e657261,
    k1 ^^^ 0x7465646279746573⟩

/-- The next word of the message goes into the state before two rounds. -/
def State.before (s : State) (d : BitVec 64) : State := { s with v3 := s.v3 ^^^ d }

/-- It goes into the state once more after them. -/
def State.behind (s : State) (d : BitVec 64) : State := { s with v0 := s.v0 ^^^ d }

/-- The state after a word of the message. -/
def State.absorb (s : State) (d : BitVec 64) : State := (s.before d).round.round.behind d

/-- The mark for the end of the message. -/
def State.close (s : State) : State := { s with v2 := s.v2 ^^^ 0xff#64 }

/-- The sum of the four words. -/
def State.sum (s : State) : BitVec 64 := s.v0 ^^^ s.v1 ^^^ s.v2 ^^^ s.v3

/-- The value for a key and the words of a message. -/
def hash (k0 k1 : BitVec 64) (words : List (BitVec 64)) : BitVec 64 :=
  (words.foldl State.absorb (start k0 k1)).close.round.round.round.round.sum

end BtcLean.SipHash

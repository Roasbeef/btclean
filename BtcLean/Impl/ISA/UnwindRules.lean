import BtcLean.Impl.ISA.UnwindBytes

/-!
  # The frame record of a function

  This is the call frame information of DWARF in `.eh_frame`. It says at each
  instruction where the caller's registers are saved.
-/

namespace BtcLean.Impl.ISA.Unwind

/-- How to find the caller's registers at one instruction. The top of the
frame is a register plus an offset. -/
structure Rules where
  /-- The register, by its DWARF number. -/
  base : Nat
  /-- The offset. -/
  offset : Nat
  /-- The saved registers, by their DWARF numbers, with the distance of each
  slot below the top of the frame. -/
  saved : List (Nat × Nat)
  /-- The bytes of arguments on the stack, which a landing removes. -/
  args : Nat
  deriving DecidableEq

/-- The rules after the frame instructions up to the offset that lies `left`
bytes ahead. At most `n` instructions are read. The slots are counted in
units of `unit` bytes. The list holds the remembered rules. -/
def rules (unit : Nat) : Nat → Nat → Bytes → Rules → List Rules → Option Rules
  | _, _, [], now, _ => some now
  | 0, _, _ :: _, _, _ => none
  | n + 1, left, b :: rest, now, kept =>
    let advance (r : Nat × Bytes) :=
      if left < r.1 then some now else rules unit n (left - r.1) r.2 now kept
    let op := b.toNat
    if op / 64 = 1 then advance (op % 64, rest)
    else if op / 64 = 2 then do
      let (slot, rest) ← uleb rest
      rules unit n left rest { now with
        saved := (op % 64, slot * unit) :: now.saved.filter (·.1 ≠ op % 64) } kept
    else if op / 64 = 3 then
      rules unit n left rest { now with saved := now.saved.filter (·.1 ≠ op % 64) } kept
    else match op with
      | 0x00 => rules unit n left rest now kept
      | 0x02 => (fixed 1 rest).bind advance
      | 0x03 => (fixed 2 rest).bind advance
      | 0x04 => (fixed 4 rest).bind advance
      | 0x0a => rules unit n left rest now (now :: kept)
      | 0x0b => match kept with
        | [] => none
        | old :: kept => rules unit n left rest { old with args := now.args } kept
      | 0x0c => do
        let (base, rest) ← uleb rest
        let (offset, rest) ← uleb rest
        rules unit n left rest { now with base, offset } kept
      | 0x0d => do
        let (base, rest) ← uleb rest
        rules unit n left rest { now with base } kept
      | 0x0e => do
        let (offset, rest) ← uleb rest
        rules unit n left rest { now with offset } kept
      | 0x2e => do
        let (args, rest) ← uleb rest
        rules unit n left rest { now with args } kept
      | _ => none

end BtcLean.Impl.ISA.Unwind

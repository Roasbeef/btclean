import BtcLean.Impl.ISA.RV64.EngineResult
import BtcLean.Impl.ISA.X86.EngineResult

/-!
  # Replay the constructor's empty-script test

  Run from the linked entry, following the real return instruction with
  one synthetic convT response. Compare the referenced message in the
  executable as well as its length. On nonempty inputs stop at the start
  of the next test without predicting the eventual verdict.
-/

namespace SpendCheck

open BtcLean.Impl.ISA BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word errorType)
open BtcLean.Impl.Btcd.RiscV (Word Memory State store64 readLE put step)

-- The selected input is the only one allowed to have an empty script.
private def initial (file : ByteArray) (base index length : Word) : Memory :=
  let image : Memory := fun p => if (p - base).toNat < file.size then
    file[(p - base).toNat]!.toBitVec else 0
  let m := store64 (store64 image 0x2008 0x3000) 0x2010 3
  let m := store64 (store64 (store64 m 0x3000 0x4000) 0x3008 0x4100) 0x3010 0x4200
  let m := store64 (store64 (store64 m 0x4030 1) 0x4130 1) 0x4230 1
  let p := 0x4000 + index * 256
  let m := store64 (store64 (store64 m (p + 40) 0x1000) (p + 48) length) (p + 56) 1
  store64 (store64 m 0x6010 0x7000) 0x8000 0x5000

private def box (m : Memory) (p : Word) : Memory :=
  ([0, 8, 16] : List Word).foldl (fun heap i => store64 heap (0xa000 + i) (readLE m (p + i) 8)) m

private def payload (m : Memory) (obj : Word) : Bool :=
  let text := "false stack entry at end of script execution".toUTF8
  let ptr := readLE m (obj + 8) 8
  obj == 0xa000 && readLE m obj 8 == 10 && readLE m (obj + 16) 8 == word text.size &&
    (List.range text.size).all (fun i => m (ptr + word i) == text[i]!.toBitVec)

private def rv (s : State) (copied : Bool) : Nat → Option Bool
  | 0 => none
  | fuel + 1 => do
    let r := s.regs
    if s.pc = btcdRV64NewEngineBase + 214 then
      guard (!copied)
      return false
    if s.pc = btcdRV64ConvTBase then
      guard (!copied && r 10 == errorType btcdRV64ErrorITab)
      return ← rv ⟨r 1, put r 10 0xa000, box s.mem (r 11)⟩ true fuel
    let t ← step s
    if t.pc = 0x5000 then
      guard (copied && readLE s.mem s.pc 4 == 0x8067)
      guard (t.regs 2 == 0x8000 && t.regs 27 == 0x6000 && t.regs 10 == 0)
      guard (t.regs 11 == btcdRV64ErrorITabBase && payload t.mem (t.regs 12))
      return true
    rv t copied fuel

private def amd (s : X86.State) (copied : Bool) : Nat → Option Bool
  | 0 => none
  | fuel + 1 => do
    let r := s.regs
    if s.pc = btcdAMD64NewEngineBase + 244 then
      guard (!copied)
      return false
    if s.pc = btcdAMD64ConvTBase then
      guard (!copied && r 0 == errorType btcdAMD64ErrorITab)
      let next := X86.put (X86.put r 4 (r 4 + 8)) 0 0xa000
      return ← amd ⟨readLE s.mem (r 4) 8, next, .unknown, box s.mem (r 3), s.fsBase⟩ true fuel
    let t ← X86.step s
    if t.pc = 0x5000 then
      guard (copied && X86.firstDecode (X86.parcels s.mem s.pc) 15 == some (.ret, 1))
      guard (t.regs 4 == 0x8008 && t.regs 5 == 0x7318 && t.regs 14 == 0x6000)
      guard (t.regs 0 == 0 && t.regs 3 == btcdAMD64ErrorITabBase && payload t.mem (t.regs 1))
      return true
    amd t copied fuel

private def run (cache : System.FilePath) : IO Unit := do
  let ri ← IO.FS.readBinFile (cache / "btcd-riscv64")
  let xi ← IO.FS.readBinFile (cache / "btcd-amd64")
  for i in [0, 1, 2] do
    for sig in [0, 1] do
      for pk in [0, 1] do
        let r : Nat → Word := fun j => match j with
          | 1 => 0x5000
          | 2 => 0x8000
          | 10 => 0x1000
          | 11 | 12 => pk
          | 13 => 0x2000
          | 14 => i
          | 27 => 0x6000
          | _ => 0
        let x : Nat → Word := fun j => match j with
          | 0 => 0x1000
          | 1 | 3 => pk
          | 4 => 0x8000
          | 5 => 0x7318
          | 6 => i
          | 7 => 0x2000
          | 14 => 0x6000
          | _ => 0
        let a := rv ⟨btcdRV64NewEngineBase, r, initial ri 0x10000 i sig⟩ false 100
        let b := amd ⟨btcdAMD64NewEngineBase, x, .unknown, initial xi 0x400000 i sig, 0⟩ false 100
        unless a == some (sig == 0 && pk == 0) && b == a do
          throw (IO.userError s!"Input {i}, lengths {sig} and {pk} gave {a} and {b}.")
  IO.println "Both machines matched 3 empty-script returns and 9 nonempty continuations each."

end SpendCheck

/-- Replay the constructor test using the checked fork executable files. -/
def main (args : List String) : IO Unit := do
  let [cache] := args | throw (IO.userError "Expected the ISA cache directory.")
  SpendCheck.run cache

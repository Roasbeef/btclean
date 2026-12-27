import BtcLean.Impl.ISA.RV64.Chain.Narrow
import BtcLean.Impl.ISA.RV64.Chain.Objects.ScriptAt

/-!
  # Scripts that a function on its own stack only reads

  `SeenAt` describes a script that lies outside the stack of a function or that
  no code can write. The scripts of a transaction, of the coin cache and of a
  caller's frame all have this form.

  Checked claims:
  * `script_seen`: a readable script apart from the stack has this form.
  * `ScriptAt.seen`: so has a script that no code can write.
  * `SeenAt.less`: a callee uses a part of the stack of its caller.
  * `SeenAt.after`: stores to the stack keep the script.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Core (Storage)
open Wide

variable {p : Permissions} {S r : Word × Nat} {m : Memory} {a data : Word} {al : Nat}
  {bytes : List UInt8}

/-- A given range is given with fewer rights. -/
theorem Given.narrow (h : Given p al r) : Given (p.only S) al r :=
  ⟨h.shown, fun x hit own => h.fixed x hit own.1⟩

/-- A readable range apart from the only writable one is given. -/
theorem given_seen (h : Shown p.readable al r) (gap : Apart S r) : Given (p.only S) al r :=
  ⟨h, fixed_narrow gap⟩

/-- A script outside the stack `S` of a function, which the function may
read. -/
def SeenAt (p : Permissions) (S : Word × Nat) (a : Word) (bytes : List UInt8) (m : Memory) :
    Prop := ScriptAt (p.only S) a bytes m

/-- A script that no code can write. -/
theorem ScriptAt.seen (h : ScriptAt p a bytes m) : SeenAt p S a bytes m := by
  obtain ⟨object, small, data, stored, text⟩ := h
  exact ⟨object.narrow, small, data, stored, text.given.narrow, text.room, text.same⟩

/-- A readable script apart from the stack of the function. -/
theorem script_seen (object : Shown p.readable 8 (a, 32)) (gap : Apart S (a, 32))
    (small : bytes.length < 2 ^ 31) (stored : Storage m a data bytes.length)
    (text : Shown p.readable 1 (data, bytes.length)) (away : Apart S (data, bytes.length))
    (room : data.toNat + bytes.length < 2 ^ 64) (same : Spells data bytes m) :
    SeenAt p S a bytes m :=
  ⟨given_seen object gap, small, data, stored, given_seen text away, room, same⟩

/-- A script apart from a stack is apart from every part of it. -/
theorem SeenAt.less {T : Word × Nat} (h : SeenAt p S a bytes m) (part : Part T S) :
    SeenAt p T a bytes m := by
  obtain ⟨object, small, data, stored, text⟩ := h
  have fewer {al : Nat} {r : Word × Nat} (g : Given (p.only S) al r) : Given (p.only T) al r :=
    ⟨g.shown, fun x hit own => g.fixed x hit ⟨own.1, part x own.2⟩⟩
  exact ⟨fewer object, small, data, stored, fewer text.given, text.room, text.same⟩

/-- Stores to the stack of the function keep the script. -/
theorem SeenAt.after {T : List (Word × Nat)} {heap : Memory} (h : SeenAt p S a bytes m)
    (stores : Changes T m heap) (stack : Span p.writable S.1 S.2) (parts : ∀ q ∈ T, Part q S) :
    SeenAt p S a bytes heap :=
  ScriptAt.frozen h fun x fixed => stores x fun q mem => Nat.not_lt.mp fun hit => by
    have inside := parts q mem x hit
    obtain ⟨j, lt, rfl⟩ := Hits.offset (r := S) inside
    exact fixed ⟨stack.2 j lt, inside⟩

end BtcLean.Impl.ISA.RV64.Chain

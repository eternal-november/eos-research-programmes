// Target-side bytecode interpreter. No plant, state, queue, race solver, wall
// clock, or verification witness is an argument. Only actual delivered view
// keys are steering inputs. A driver must establish that those keys come from
// its declared report channel.
export function controllerProgram(image) {
  let pc=image.initial, started=false, finished=false;
  const issue=()=>{
    const action=image.rows[pc].act.slice();
    if(action[0]==="finish")finished=true;
    return action;
  };
  return {
    start() {
      if(started) throw Error("controller start already consumed");
      started=true;
      return issue();
    },
    receive(delivered) {
      if(!started||finished)throw Error("no controller handler is enabled");
      if(!Object.hasOwn(image.rows[pc].on,delivered))
        throw Error("undeclared delivered view for this instruction");
      pc=image.rows[pc].on[delivered];
      return issue();
    },
  };
}

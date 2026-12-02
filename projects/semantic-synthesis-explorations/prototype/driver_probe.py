import json, math
import numpy as np
from rps.robotarium_abc import ARobotarium
from rps.utilities.controllers import create_pose_controller_hybrid,create_uni_position_controller
class WheelInterface:
    WHEEL_RADIUS=ARobotarium.WHEEL_RADIUS
    BASE_LENGTH=ARobotarium.BASE_LENGTH
    MAX_WHEEL_VELOCITY=ARobotarium.MAX_WHEEL_VELOCITY
    _threshold=ARobotarium._threshold
    _uni_to_diff=ARobotarium._uni_to_diff
    _diff_to_uni=ARobotarium._diff_to_uni
def run(kind,yaw,start,steps):
    step=ARobotarium.TIME_STEP
    ctrl=create_uni_position_controller() if kind=='position' else create_pose_controller_hybrid()
    z=np.asarray(start,dtype=float).reshape(3,1)
    g=np.asarray([.22,0] if kind=='position' else [.22,0,yaw]).reshape((-1,1))
    rows=[]
    for i in range(steps):
        u,w=WheelInterface()._threshold(ctrl(z,g))[:,0]
        z[:,0] += [step*u*math.cos(z[2,0]), step*u*math.sin(z[2,0]),step*w]
        z[2,0] = math.atan2(math.sin(z[2,0]),math.cos(z[2,0]))
        rows.append([*z[:,0],u,w])
    return rows
